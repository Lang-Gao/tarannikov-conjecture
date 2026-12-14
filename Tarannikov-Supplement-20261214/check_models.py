"""Generate and check the tree representatives using Python and NumPy.

The check enumerates trees, not arbitrary spectra. Each Walsh check is exact:
the signed autocorrelation is computed on every nonzero support difference.
"""
from __future__ import annotations

import argparse
import csv
from functools import lru_cache
import hashlib
from itertools import combinations_with_replacement
from pathlib import Path

import numpy as np


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(None)
def trees(h):
    if h == 0:
        return ((),)
    result = list(combinations_with_replacement(trees(h - 1), 2))
    if h >= 2:
        result.extend(combinations_with_replacement(trees(h - 2), 4))
    return tuple(sorted(result, key=notation))


def notation(t):
    return ("B" if len(t) == 2 else "Q") + "(" + ",".join(map(notation, t)) + ")" if t else "L"


def cherries(t):
    return (t == ((), ())) + sum(cherries(a) for a in t)


def spectrum(t, h):
    """Use one independent bit per leaf and 1 or 3 per internal node."""
    m = 1 << h
    next_leaf = 0
    next_bit = m
    out = []

    def visit(node, path):
        nonlocal next_leaf, next_bit
        if not node:
            tag = 1 << next_leaf
            next_leaf += 1
            require(len(path) == m, "wrong weighted leaf depth")
            # The label sum is one; remove a redundant bit.
            out.extend(((tag ^ x) >> 1, sign) for x, sign in path)
            return
        offset = next_bit
        next_bit += len(node) - 1
        for j, child in enumerate(node):
            if len(node) == 2:
                choices = [(0, 1), (1, (-1) ** j)]
            else:
                # Physical basis vectors and sign bits for the four root children.
                a, b, u, v = ((1, 2, 0, 0), (1, 4, 1, 0), (3, 5, 1, 0), (2, 4, 1, 1))[j]
                choices = [((a * x) ^ (b * y), (-1) ** (u*x + v*y))
                           for x in range(2) for y in range(2)]
            visit(child, [(x ^ (w << offset), sign * val)
                          for x, sign in path for w, val in choices])

    visit(t, [(0, 1)])
    require(next_bit == 2*m - 1 and next_leaf == m, "coordinate allocation")
    return sorted(out)


def binary_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            pivot = x.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = x
                break
            x ^= pivots[pivot]
    return len(pivots)


def recover(scores, h):
    """Recursively recognize groups; projected sites may occur repeatedly."""
    if h == 0:
        require(np.all(scores == 2), "wrong one-point score")
        return ()
    if h == 1:
        require(np.all(scores == 4), "wrong height-one score")
        return ((), ())
    unseen = np.ones(len(scores), dtype=bool)
    groups = []
    while unseen.any():
        i = int(np.flatnonzero(unseen)[0])
        group = scores[i] > 4
        require(group[i] and np.all(unseen[group]), "inconsistent branch")
        require(np.all(scores[np.ix_(group, group)] > 4), "threshold inside branch")
        require(np.all(scores[np.ix_(group, ~group)] == 4), "cross-branch multiplicity")
        groups.append(np.flatnonzero(group))
        unseen[group] = False
    n = len(groups)
    require(n in (2, 4), "bad arity")
    subtrees = []
    for g in groups:
        require(len(g) * n == len(scores), "group size")
        local = scores[np.ix_(g, g)]
        require(np.all(local % n == 0), "non-integral projection")
        subtrees.append(recover(local // n, h - (1 if n == 2 else 2)))
    return tuple(sorted(subtrees, key=notation))


def check(points, h):
    m = 1 << h
    n = m*m
    require(len(points) == n, "support cardinality")
    xs, signs = zip(*points)
    require(all(x >= 0 and x < 1 << 63 for x in xs), "unsigned 63-bit limit")
    require(len(set(xs)) == n, "duplicate site")
    require(all(abs(a) == 1 for a in signs), "non-unit sign")
    r = binary_rank(x ^ xs[0] for x in xs)
    require(r == 2*m - 2, "affine rank")
    x = np.array(xs, dtype=np.uint64)
    s = np.array(signs, dtype=np.int64)
    i, j = np.triu_indices(n, 1)
    diffs = x[i] ^ x[j]
    # Sort once. Each run of equal XOR must have exactly zero signed sum.
    order = np.argsort(diffs, kind="stable")
    d = diffs[order]
    scores = np.full((n, n), 2*m, dtype=np.int32)
    if len(d):
        runs = np.r_[0, np.flatnonzero(d[1:] != d[:-1]) + 1]
        products = (s[i] * s[j])[order]
        require(np.all(np.add.reduceat(products, runs) == 0), "signed autocorrelation")
        counts = np.diff(np.r_[runs, len(d)])
        multiplicity = np.repeat(np.minimum(2*counts, 2*m), counts)
        scores[i[order], j[order]] = multiplicity
        scores[j[order], i[order]] = multiplicity
    return r, recover(scores, h)


def text_sample(points):
    return "".join(f"{x}\t{s}\n" for x, s in points)


def must_reject(points, h, issue):
    try:
        check(points, h)
    except ValueError as err:
        require(str(err) == issue, f"unexpected rejection {err}")
    else:
        raise AssertionError(f"invalid input accepted for {issue}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--max-h", type=int, choices=range(6), default=5)
    p.add_argument("--catalog", type=Path, help="write a fresh UTF-8 CSV catalogue")
    p.add_argument("--examples", type=Path, help="write two-column TSV representatives")
    args = p.parse_args()
    if args.examples:
        args.examples.mkdir(parents=True, exist_ok=True)
    rows = []
    for h in range(args.max_h + 1):
        shapes = trees(h)
        require(len(shapes) == (1, 1, 2, 4, 15, 155)[h], "tree count")
        seen = set()
        for idx, t in enumerate(shapes, 1):
            pts = spectrum(t, h)
            rank, decoded = check(pts, h)
            require(t == decoded and decoded not in seen, "tree recovery")
            seen.add(decoded)
            data = text_sample(pts).encode("ascii")
            name = f"h{h}-{idx:03d}.tsv"
            rows.append((name, h, len(pts), rank, 3**cherries(t), notation(t),
                         hashlib.sha256(data).hexdigest()))
            if args.examples:
                with (args.examples / name).open("xb") as stream:
                    stream.write(data)
        print(f"h={h}  sites={4**h}  affine_rank={2**(h+1)-2}  recovered={len(seen)}")
    # Negative controls with known failure modes.
    pts = spectrum(trees(2)[0], 2)
    x, a = pts[0]
    must_reject([(x, -a)] + pts[1:], 2, "signed autocorrelation")
    must_reject([pts[1]] + pts[1:], 2, "duplicate site")
    must_reject([(0, 1), (1, 1), (2, 1), (4, -1)], 1, "affine rank")
    print(f"PASS  {len(rows)} representatives, 3 negative controls")
    if args.catalog:
        with args.catalog.open("x", encoding="utf-8", newline="") as f:
            out = csv.writer(f, lineterminator="\n")
            out.writerow(("name", "h", "sites", "affine_rank", "predicted_splits", "tree", "sha256_tsv"))
            out.writerows(rows)


if __name__ == "__main__":
    main()
