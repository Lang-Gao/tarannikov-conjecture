# Tarannikov 猜想 · Tarannikov’s conjecture

**平台布尔函数 Walsh 谱支撑的最大仿射秩**

**Maximum affine rank of the Walsh support of a plateaued Boolean function**

[中文证明](Tarannikov-Core-Review-2026-12-12-ZH-EN.md#zh) · [English proof](Tarannikov-Core-Review-2026-12-12-ZH-EN.md#en) · [Lean 4](Tarannikov-Lean-20261212/README.md) · [复现 / Reproduce](#verify)

```math
\boxed{\displaystyle M_h=2^{h+1}-2\qquad(h=0,1,2,\ldots)}
```

## 结论

设布尔函数的 Walsh 谱恰有 $`4^h`$ 个非零系数且它们等模。允许变量数变化，$`M_h`$ 是支撑 $`S`$ 的最大仿射秩，即 $`\dim_{\mathbb F_2}\langle x-y:x,y\in S\rangle`$ 的最大值。上式给出上界，同时有例子达到等号。

Yuriy Tarannikov 在 [IACR ePrint 2005/399](https://eprint.iacr.org/2005/399) 第 19 页构造了正整数 $`h`$ 下从 $`2h`$ 到 $`2^{h+1}-2`$ 的所有秩，在第 21 页猜想上端点最优。见 [2006 年俄文期刊版](https://www.mathnet.ru/eng/dm65) 第 137 页及其[英译版](https://doi.org/10.1515/156939206778609769)。本文证明普适上界，并包含 $`h=0`$ 的单点情形。

**复核入口。** [手证的定理 1](Tarannikov-Core-Review-2026-12-12-ZH-EN.md#zh) 允许一般整数系数。把一个支撑点移到零，再应用该定理，即得到等幅谱的仿射秩界。Lean 中可从 [`sizedRanks`](Tarannikov-Lean-20261212/Tarannikov/AuditStatement.lean#L334) 和 [`support_size_boolean_sharp`](Tarannikov-Lean-20261212/Tarannikov/AuditStatement.lean#L357) 核对原命题及达到性。

## Result

Suppose a Boolean function has exactly $`4^h`$ nonzero Walsh coefficients, all of equal magnitude. Varying the number of variables, let $`M_h`$ be the maximum affine rank of their support $`S`$, measured by $`\dim_{\mathbb F_2}\langle x-y:x,y\in S\rangle`$. The formula gives the upper bound and it is attained.

For positive integers $`h`$, Yuriy Tarannikov constructed all ranks from $`2h`$ to $`2^{h+1}-2`$ in [IACR ePrint 2005/399](https://eprint.iacr.org/2005/399), p. 19, and conjectured optimality on p. 21. See also the [2006 Russian journal article](https://www.mathnet.ru/eng/dm65), p. 137, and its [English translation](https://doi.org/10.1515/156939206778609769). The proof here establishes the universal upper bound and includes the singleton case $`h=0`$.

**Where to start.** [Theorem 1](Tarannikov-Core-Review-2026-12-12-ZH-EN.md#en) treats general integer coefficients. Translating a support point to zero and applying the theorem gives the affine rank bound for the equal-magnitude case. For the exact statement and attainment in Lean, read [`sizedRanks`](Tarannikov-Lean-20261212/Tarannikov/AuditStatement.lean#L334) and [`support_size_boolean_sharp`](Tarannikov-Lean-20261212/Tarannikov/AuditStatement.lean#L357).

<a id="verify"></a>

## 复现 / Reproduce

安装 [elan](https://github.com/leanprover/elan)、Git 和 Python 3.10 或更高版本后，从仓库根目录依次运行下列命令。首次获取依赖需要网络。Windows 可将 `python3` 换成 `python`。

With [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer, run these commands from the repository root. Initial dependency downloads require network access. On Windows, use `python` if needed.

```sh
cd Tarannikov-Lean-20261212
lake exe cache get
lake build
python3 -B verify.py
```

[本地核验记录](Tarannikov-Lean-20261212/verification.txt)使用 Lean 4.19.0 和 mathlib v4.19.0。脚本在空目录中复建 25 个模块，检查 24 个不同定理的公理报告，并用同一 Lean 内核重放 462 个不同逻辑声明。详见[离线命令与核验范围](Tarannikov-Lean-20261212/README.md)和 [CI 配置](.github/workflows/verify.yml)。

The [local verification record](Tarannikov-Lean-20261212/verification.txt) uses Lean 4.19.0 and mathlib v4.19.0. The script rebuilds 25 modules in a fresh directory, checks axiom reports for 24 distinct theorems and replays 462 distinct logical declarations with the same Lean kernel. See [offline commands and scope](Tarannikov-Lean-20261212/README.md) and the [CI workflow](.github/workflows/verify.yml).

## 协作与复核 / Contributions and review

项目负责人确定研究方向并亲自复跑了主证明。GPT（Codex）参与数学推导、撰写与 Lean 形式化。Gemini 提供了证明表述和文献方面的复核意见。Opus 和 Kimi 参与了部分复核。欢迎数学与 Lean 社区独立复核，尤其欢迎指出相关的先行工作。

The project lead directed the research and reran the main proof locally. GPT (Codex) contributed to the mathematical argument, exposition and Lean formalisation. Gemini provided feedback on the exposition and references. Opus and Kimi reviewed selected parts of the work. We welcome independent mathematical and Lean reviews, including pointers to prior work.
