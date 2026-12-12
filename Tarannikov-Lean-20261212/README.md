# Lean 4 核验 / Checking the Lean 4 proof

[项目首页 / Overview](../README.md) · [双语证明 / Proof](../Tarannikov-Core-Review-2026-12-12-ZH-EN.md) · [本地记录 / Local record](verification.txt)

**先核对命题。** [AuditStatement.lean](Tarannikov/AuditStatement.lean#L334) 中的 `sizedRanks` 在二元坐标空间上取所有符号函数，要求非零归一化 Fourier 系数等模且个数为四的指定次幂。`differenceRank` 取支撑两两差的线性秩。[最终定理](Tarannikov/AuditStatement.lean#L357) 中的 `IsGreatest` 同时证明上界及达到性。

**Check the statement first.** In [AuditStatement.lean](Tarannikov/AuditStatement.lean#L334), `sizedRanks` ranges over sign functions on binary coordinate spaces. It requires equal magnitudes on the support and a specified power of four as its size. `differenceRank` takes the linear rank of pairwise support differences. The [final theorem](Tarannikov/AuditStatement.lean#L357) uses `IsGreatest` to prove both the bound and attainment.

```lean
theorem support_size_boolean_sharp (h : ℕ) : IsGreatest (sizedRanks h) (2^(h+1)-2) := by
  rw [sizedRanks_eq_signRanks]
  exact normalized_boolean_sharp h
```

## 使用 Lake / With Lake

在本目录运行。需要 Git、[elan](https://github.com/leanprover/elan) 和 Python 3.10 或更高版本。[工具链](lean-toolchain)指定 Lean 4.19.0，[配置](lakefile.toml)指定 mathlib v4.19.0，[锁文件](lake-manifest.json)记录依赖提交。第一次获取依赖要联网。Windows 下可用 `python` 代替 `python3`。

Run from this directory with Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or newer. The [toolchain file](lean-toolchain) selects Lean 4.19.0, the [Lake configuration](lakefile.toml) selects mathlib v4.19.0 and the [manifest](lake-manifest.json) pins the dependency commits. The first dependency download needs network access. Use `python` on Windows if needed.

```sh
lake exe cache get
lake build
python3 -B verify.py
```

`lake build` 构建项目库。最后一条命令另行在 `.lake/verification/proof-*/` 下生成全新的构建和 `verification.txt`。可用 `--work` 指定其他输出父目录，用 `--jobs 1` 降低并发量。

`lake build` builds the library. The last command performs a separate clean build and writes `verification.txt` under `.lake/verification/proof-*/`. Choose an output parent with `--work` or reduce parallelism with `--jobs 1`.

## 已备齐依赖时离线核验 / Offline with prebuilt dependencies

若已有本地 Lean 4.19.0 可执行文件和配套的 mathlib v4.19.0、Batteries 等依赖的编译产物，可以跳过上述 Lake 步骤。下例在 Bash 中使用相对路径，请按本地布局替换。`--mathlib` 指向包含 `lean-toolchain` 及 `.lake/build/lib/lean/Mathlib/Tactic.olean` 的库根目录。`--packages` 指向含 `batteries` 等子目录的目录，常见布局可省略此参数。

If a local Lean 4.19.0 executable, mathlib v4.19.0 and its compiled dependencies are available, the Lake steps above can be skipped. Adjust the relative paths in this Bash example to the local layout. `--mathlib` points to the library root containing `lean-toolchain` and `.lake/build/lib/lean/Mathlib/Tactic.olean`. `--packages` points to the parent of `batteries` and the other packages. It can be omitted for the standard layouts.

```sh
python3 -B verify.py \
  --lean ../toolchain/bin/lean \
  --mathlib ../packages/mathlib \
  --packages ../packages \
  --work ../replay --jobs 2
```

## 核验边界 / Scope of verification

- [`verify.py`](verify.py) 以 `--trust=0` 复建全部工程模块，搜索路径只加入新构建和上游库。它检查每条匹配的公理报告，要求覆盖 15 个指定定理，允许的公理仅为 `propext`、`Classical.choice` 和 `Quot.sound`。
- [`KernelReplay.lean`](KernelReplay.lean) 在只导入上游模块的环境中重放工程逻辑声明。它拒绝新增公理和不一致的重复声明，跳过特定编译器辅助项。重放使用同一 Lean 内核，依赖预编译的上游库。
- [随附记录](verification.txt)来自 Windows 本地运行。25 个模块通过，24 个不同定理报告了公理依赖，462 个不同逻辑声明通过重放，跳过 246 个编译器辅助项并核对 4 个重复声明。记录末尾的 SHA-256 覆盖 26 个 Lean 文件、`lean-toolchain`、`lakefile.toml` 和核验脚本。并行完成顺序及平台信息可能不同。

- [`verify.py`](verify.py) rebuilds every project module with `--trust=0`. Only the new build and upstream libraries are added to the search path. It checks each matching axiom report and requires reports for 15 named theorems. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
- [`KernelReplay.lean`](KernelReplay.lean) replays project declarations in an environment importing only upstream modules. It rejects new axioms and inconsistent duplicates, skipping specific compiler helpers. Replay uses the same Lean kernel and relies on precompiled upstream libraries.
- The [included record](verification.txt) comes from a local Windows run. All 25 modules passed, with axiom reports for 24 distinct theorems. The kernel replayed 462 distinct logical declarations. The checker skipped 246 compiler helpers and checked 4 duplicate declarations. SHA-256 hashes cover 26 Lean files, `lean-toolchain`, `lakefile.toml` and the verification script. Completion order and platform information can vary.
