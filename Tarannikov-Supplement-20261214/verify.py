"""Clean offline Lean 4.19 build, theorem-axiom check and kernel replay.

This script never installs or downloads dependencies. It uses a new output
directory for each run. It does not add any pre-existing project output to
LEAN_PATH. See README.md for prerequisites and commands.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
KEY = {
    "integer_bound", "affine_bound", "boolean_iff", "support_card", "attain",
    "sharp", "boolean_sharp", "all_orders", "order_five", "asymptotic",
    "single_cell_remainder", "homogenizedRank_eq_affine_dimension",
    "StatementAudit.signRanks_eq_attainableRanks",
    "StatementAudit.normalized_boolean_sharp", "StatementAudit.support_size_boolean_sharp",
}
KEY.update({
    "Centre.slope",
    "Centre.attain",
    "Centre.bound",
    "Centre.sharp_centre",
    "Centre.sharp_peak",
    "Centre.grid_bound",
    "Centre.sharp_indicator",
    "Centre.two_step_bound",
    "Centre.nonedge_shift",
    "Centre.signed_normal",
    "Centre.Pulse.jump",
    "Centre.Pulse.disjoint",
    "Centre.variable_packing",
    "Centre.deep_bound",
    "Centre.cap_line",
    "Centre.cap_join",
    "Centre.Join.spans",
    "Centre.Join.flat",
    "Centre.centre_thirty",
    "Centre.peak_one",
    "Centre.sparse_indicator",
    "Centre.cap_minimum",
    "Centre.exact_grid",
    "Centre.complement_rank",
    "Centre.sharp_exact",
})
KEY.update({
    "Branch.extend_weight",
    "Branch.extend_dimension",
    "Branch.extend_sep",
    "Branch.score_child",
    "Branch.root_test",
    "Branch.binary",
    "Branch.quartet",
    "Branch.encode_extreme",
    "Branch.treeClass_injective",
    "Branch.class_count_iff",
    "Branch.count_if_exhaustive",
    "Branch.at_least_155",
    "Branch.binary_pairs",
    "Branch.quartet_pairs",
    "Portrait.affine_from_four",
    "Portrait.colour_balance",
    "Portrait.four_point_rigidity",
    "Portrait.pair_classification",
    "Centre.booleanPeaks_eq",
    "Centre.sharp_boolean_peak",
    "Centre.peak_table",
    "Portrait.extremal_unit",
    "Portrait.extremal_iff",
    "Portrait.mapsTo_iff",
    "Portrait.orbit_iff",
    "Portrait.realize",
    "Portrait.extract",
    "Portrait.rigidity",
    "Branch.arity",
    "Branch.descend",
    "Branch.recover",
    "Branch.tree_unique",
    "Branch.number",
    "Branch.first_six",
    "Branch.children_spec",
    "Branch.compile",
    "Branch.tree_realizes",
    "Portrait.unlabelled_iff",
    "Portrait.two_weights",
    "Branch.generated_iff",
})
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = re.compile(r"'Tarannikov\.([\w.]+)' depends on axioms: \[([^]]*)\]")
IMPORT = re.compile(r"^import\s+(Tarannikov(?:\.[a-zA-Z0-9_]+)*)\s*$", re.M)
BANNED = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|sorryAx|run_tac|extern)\b")


def sources():
    files = [ROOT / "Tarannikov.lean", *sorted((ROOT / "Tarannikov").rglob("*.lean"))]
    modules = {}
    for p in files:
        name = ".".join(p.relative_to(ROOT).with_suffix("").parts)
        src = p.read_text(encoding="utf-8")
        if (bad := BANNED.search(src)):
            raise RuntimeError(f"Forbidden token in {name}: {bad.group()}")
        modules[name] = (p, set(IMPORT.findall(src)))
    required = {"Tarannikov"}
    while True:
        expanded = required.union(*(modules[m][1] for m in required))
        if expanded == required:
            break
        required = expanded
    if required != set(modules):
        raise RuntimeError(f"Unreferenced modules: {set(modules) - required}")
    return modules


def source_hashes():
    roots = [ROOT / x for x in ("Tarannikov.lean", "KernelReplay.lean", "lean-toolchain",
                               "lakefile.toml", "verify.py")]
    files = roots + sorted((ROOT / "Tarannikov").rglob("*.lean"))
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in files}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, default=ROOT / ".lake/packages/mathlib",
                   help="mathlib 4.19.0 root with prebuilt .olean files")
    p.add_argument("--packages", type=Path, help="directory of mathlib's compiled dependencies")
    p.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    p.add_argument("--work", type=Path, help="output parent for unique clean builds")
    p.add_argument("--jobs", type=int, default=2)
    args = p.parse_args()
    if args.jobs < 1:
        p.error("--jobs must be positive")
    if not args.work:
        args.work = ROOT / ".lake" / "verification"
    lean = shutil.which(args.lean)
    if not lean:
        p.error("Lean executable not found. Set --lean.")
    lean = str(Path(lean).absolute())
    mathlib = args.mathlib.resolve()
    mathbuild = mathlib / ".lake/build/lib/lean"
    if not (mathbuild / "Mathlib/Tactic.olean").is_file():
        p.error("The specified directory has no prebuilt Mathlib.Tactic.")
    if (mathlib / "lean-toolchain").read_text().strip() != (ROOT / "lean-toolchain").read_text().strip():
        p.error("Lean version mismatch between the package and mathlib.")
    packages = args.packages
    if packages is None:
        packages = mathlib / ".lake/packages"
        if not packages.is_dir() or not (packages / "batteries").is_dir():
            packages = mathlib.parent
    deps = [d / ".lake/build/lib/lean" for d in sorted(packages.iterdir())
            if d.resolve() != mathlib and (d / ".lake/build/lib/lean").is_dir()]
    if not any((d / "Batteries").is_dir() for d in deps):
        p.error("No compiled Batteries found. Set --packages to mathlib's dependency directory.")
    modules = sources()
    before = source_hashes()
    args.work.mkdir(parents=True, exist_ok=True)
    tmp = Path(tempfile.mkdtemp(prefix="proof-", dir=args.work)).resolve()
    build = tmp / "build"
    build.mkdir()
    env = dict(os.environ)
    env.update(LEAN_PATH=os.pathsep.join(map(str, (build, mathbuild, *deps))),
               TEMP=str(tmp), TMP=str(tmp), TMPDIR=str(tmp))
    print(f"Clean output: {tmp}", flush=True)
    start = time.monotonic()

    def run(*params):
        res = subprocess.run([lean, *map(str, params)], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        if res.returncode:
            raise RuntimeError(f"lean {' '.join(map(str, params))}\n{res.stdout}")
        return res.stdout.strip()

    version = run("--version")
    if not re.search(r"version 4\.19\.0(?:,|\s|\))", version):
        p.error(f"Expected Lean 4.19.0, found {version}")
    print(version, flush=True)
    lines = [version]

    def check(name):
        f = modules[name][0].relative_to(ROOT)
        out = (build / f).with_suffix(".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        data = run("-j2", "--trust=0", "-o", out, f)
        if not out.is_file() or re.search(r"warning:|error:|sorryAx", data):
            raise RuntimeError(f"Unclean compilation {f}\n{data}")
        return data

    # Some offline installations cache only the transitive closure of
    # Mathlib.Tactic. Fill the six additional upstream imports in isolation.
    # A directory named Mathlib shadows the whole library in LEAN_PATH.
    if not (mathbuild / "Mathlib/Data/Sym/Card.olean").is_file():
        print("Preparing an isolated copy of mathlib object files for Sym.Card.", flush=True)
        for f in (mathbuild / "Mathlib").rglob("*.olean"):
            dest = build / f.relative_to(mathbuild)
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(f, dest)
        for mod in ("Data.Sym.Sym2.Init", "Data.Sym.Sym2", "Data.List.Sym",
                    "Data.Multiset.Sym", "Data.Finset.Sym", "Data.Sym.Card"):
            rel = Path("Mathlib", *mod.split("."))
            target = build / rel.with_suffix(".olean")
            if target.exists():
                continue
            target.parent.mkdir(exist_ok=True, parents=True)
            print(f"Building upstream Mathlib.{mod}", flush=True)
            run("-j2", "--trust=0", "-R", mathlib, "-o", target, mathlib / rel.with_suffix(".lean"))
            if not target.is_file():
                raise RuntimeError(f"Cannot prepare upstream {mod}")
    seen = set()
    pending = set(modules)
    running = {}
    done = set()
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            ready = sorted(m for m in pending if modules[m][1] <= done)
            for name in ready[:args.jobs - len(running)]:
                pending.remove(name)
                running[pool.submit(check, name)] = name
            if not running:
                raise RuntimeError(f"Cyclic dependency: {pending}")
            finished, _ = cf.wait(running, return_when=cf.FIRST_COMPLETED)
            for future in finished:
                name = running.pop(future)
                data = future.result()
                for theorem, axioms in AXIOMS.findall(data):
                    used = set(axioms.split(", "))
                    if not used <= ALLOWED_AXIOMS:
                        raise RuntimeError(f"Unexpected axioms: {theorem}, {axioms}")
                    seen.add(theorem)
                done.add(name)
                print(f"{len(done)}/{len(modules)} {name}: OK", flush=True)
                lines.append(f"{name}: OK")
                if data:
                    lines.append(data)
    if KEY - seen:
        raise RuntimeError(f"Missing axiom reports: {KEY - seen}")
    replay = run("--trust=0", "--run", "KernelReplay.lean", *sorted(modules))
    if "Kernel replay passed" not in replay or "warning:" in replay:
        raise RuntimeError(replay)
    print(replay, flush=True)
    if before != source_hashes():
        raise RuntimeError("The inputs changed during verification.")
    lines.extend([replay, f"Key theorem reports: {len(KEY)}/{len(KEY)}",
                  "SHA-256 of the inputs",
                  *(f"{v}  {k}" for k, v in sorted(before.items()))])
    (tmp / "verification.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"PASS ({len(modules)} modules, {len(seen)} axiom reports, {time.monotonic()-start:.1f}s)")


if __name__ == "__main__":
    main()
