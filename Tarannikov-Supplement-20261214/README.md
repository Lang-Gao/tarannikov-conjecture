# 整数谱精确秩与极值谱分类
# Sharp ranks of integer spectra and classification of extremizers

2026-12-14 · Lean 4.19.0 · mathlib v4.19.0

[主证明 / Main proof](../README.md) · [中文](#zh) · [English](#en) · [复跑 / Reproduce](#verify) · [核验记录 / Verification](verification.txt) · [独立审查 / Review](REVIEW.md) · [代表目录 / Catalogue](representatives.csv)

<a id="zh"></a>

## 中文

本补充独立于此前发布的[全阶主证明](../README.md)。给定有限维二元空间 $`G`$ 和整数数组 $`A:G\to\mathbb Z`$，要求未归一 Walsh 变换在**每个**频率取 $`\pm m`$，其中 $`m=2^h`$，$`h\ge0`$。所有最大值均允许环境维数变化。线性秩取非零系数位置张成的维数，仿射秩取支撑点差张成的维数。

### 一、给定中心或峰值的精确公式

```math
R_h(b)=\sum_{j=0}^h\min(b,2^j)
=\min_{1\le j\le h+1}\{jb+2^{h+1-j}-1\}.
```

| 给定量 | 范围 | 精确最大值 | 核验定理 |
|---|---|---|---|
| 中心 $`c=\lvert A_0\rvert`$ | $`0\le c\le m`$ | 线性秩 $`R_h(m-c)`$ | [sharp_centre](Tarannikov/CentreSharp.lean) |
| 峰值 $`p=\max_x\lvert A_x\rvert`$ | $`1\le p\le m`$ | 仿射秩 $`R_h(m-p)`$ | [sharp_peak](Tarannikov/CentreSharp.lean) |

两式都包含上界和达到例。布尔符号函数取 $`A=m\widehat f`$，其中 Fourier 系数按平均值归一化，并要求 $`A`$ 逐点为整数。[sharp_boolean_peak](Tarannikov/PeakProfile.lean) 使用实际峰值 $`p`$。另有指标函数的[密度与格点版本](Tarannikov/CentreGrid.lean)以及[精确分母版本](Tarannikov/CentreExact.lean)。

$`h=5`$ 时，$`m=32`$。只有 $`p=1`$ 这一列必有 1024 个支撑点。

| $`p`$ | 1 | 2 | 4 | 8 | 16 | 24 | 30 | 31 | 32 |
|---|---|---|---|---|---|---|---|---|---|
| 最大仿射秩 | 62 | 61 | 59 | 55 | 47 | 31 | 11 | 6 | 0 |

### 二、达到全局最大仿射秩的谱

任意达到 $`2m-2`$ 的整数谱自动是单位谱。压缩到支撑的仿射张成后，允许仿射换元、整体常号和字符调号。以下两种描述各有用途。

* **完整的二元码与点对刻画，Lean 双向证明。** 取 $`m^2`$ 个带号顶点，把点对分色，每种非对角颜色中正负积平衡。同色对给出四点二元线性方程。解空间分离所有坐标且维数为 $`2m-1`$ 时，在它的对偶空间取坐标求值列并放回符号，即得极值谱。任一极值谱都能如此生成。等价判定允许任意重新编号。见[第 9 章](proofs/09-Pairs.md)、[四点判据](Tarannikov/PairColour.lean)、[未编号等价](Tarannikov/Unlabelled.lean)。
* **无序树分类，完整手证和部分形式化。** 每个极值谱由 $`m`$ 张两两不交、符号为仿射字符的 $`h`$ 维平面构成。等价类由根到叶加权深度均为 $`h`$ 的无序二叉、四叉树分类，边权分别为一、二。[第 8 章](proofs/08-Recovery.md)给出从树生成坐标并由点对重数反推树的公式。

| $`h`$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| 支撑点数 | 1 | 4 | 16 | 64 | 256 | 1024 |
| 最大仿射秩 | 0 | 2 | 6 | 14 | 30 | 62 |
| 等价类数 | 1 | 1 | 2 | 4 | 15 | 155 |

**核验边界。** Lean 已证明[每棵树都能达到极值](Tarannikov/TreeRealize.lean)、[不同树的无符号支撑也能区分](Tarannikov/RecoverTree.lean)、[多重集递推](Tarannikov/ShapeCount.lean)与[五阶至少 155 类](Tarannikov/ClassCount.lean)。一般极值谱必有完整整拆、因而树族覆盖全部等价类，依据第 4 至 7 章解析证明。Lean 的 `count_if_exhaustive` 显式以 `Exhaustive h` 为前提。因而“恰好 155 类”使用手证。原主猜想、精确秩公式、点对刻画及下界均不依赖这一前提。本文未主张固定中心下的所有整数取等行均有唯一标记树。

<a id="en"></a>

## English

This supplement is separate from the previously released all-orders proof. Let $`A:G\to\mathbb Z`$ be an integer array on a finite binary vector space. Its unnormalized Walsh transform must take values $`\pm m`$ at **every** frequency, with $`m=2^h`$ and $`h\ge0`$. The ambient dimension may vary. Linear rank is the dimension spanned by the occupied sites. Affine rank is the dimension spanned by their differences.

### 1. Exact profile

```math
R_h(b)=\sum_{j=0}^h\min(b,2^j)
=\min_{1\le j\le h+1}\{jb+2^{h+1-j}-1\}.
```

Fixing $`c=\lvert A_0\rvert`$ in $`[0,m]`$ gives maximum **linear rank** $`R_h(m-c)`$. Fixing $`p=\max_x\lvert A_x\rvert`$ in $`[1,m]`$ gives maximum **affine rank** $`R_h(m-p)`$. Both are [sharp, including attainment](Tarannikov/CentreSharp.lean). For a sign function use $`A=m\widehat f`$ with normalized Fourier coefficients and integer entries. The [peak theorem and table](Tarannikov/PeakProfile.lean) use the actual scaled peak. At $`h=5`$ the peaks $`1,2,4,8,16,24,30,31,32`$ yield $`62,61,59,55,47,31,11,6,0`$ respectively. Only the first has 1024 occupied sites. See also [indicator density and grid](Tarannikov/CentreGrid.lean) and [exact denominator](Tarannikov/CentreExact.lean).

### 2. All spectra of globally maximal affine rank

Every integer extremizer of rank $`2m-2`$ has only unit nonzero coefficients. After compression to the affine hull, allow affine coordinate changes, an overall sign and character modulation.

* **Binary codes and pair colours, proved in both directions in Lean.** Start with $`m^2`$ signed vertices and balance the positive and negative products in each off-diagonal colour. Equal colours impose binary four-point equations. If the solution space separates coordinates and has dimension $`2m-1`$, its coordinate evaluations in the dual, with the assigned signs, form an extremizer. Every extremizer occurs. The equivalence test includes arbitrary reindexing. See [Chapter 9](proofs/09-Pairs.md), the [pair criterion](Tarannikov/PairColour.lean) and [unlabelled equivalence](Tarannikov/Unlabelled.lean).
* **Unordered trees, full written proof and partial formalization.** Each extremizer is a disjoint union of $`m`$ affine $`h`$-flats bearing affine characters. Its class is specified by an unordered tree of weighted leaf depth $`h`$ with binary and four-way steps of weight one and two. [Chapter 8](proofs/08-Recovery.md) constructs the coordinates and recovers the tree from pair multiplicities.

At orders zero through five the affine maxima are $`0,2,6,14,30,62`$ and the numbers of classes are $`1,1,2,4,15,155`$. Lean proves [attainment by every tree](Tarannikov/TreeRealize.lean), [distinction even without signs](Tarannikov/RecoverTree.lean), [tree counts](Tarannikov/ShapeCount.lean) and [at least 155 classes at order five](Tarannikov/ClassCount.lean). Chapters 4–7 supply the written proof of complete splitting and coverage. The theorem `count_if_exhaustive` takes `Exhaustive h` as an explicit hypothesis. The exact class count uses the written proof. The original theorem, sharp profiles, code and pair characterizations, and lower bound are independent of this hypothesis. We make no claim of unique marked trees for all integer rows at a prescribed centre.

### 证明导航 / Proof guide

1. [基础整数秩界 / Integer bound](proofs/01-Foundation.md)
2. [精确公式和达到例 / Profile and attainment](proofs/02-Profile.md)
3. [分段上界 / Upper envelope](proofs/03-Upper.md)
4. [终止等号态 / Terminal equality](proofs/04-Terminal.md)
5. [极大法向分割 / Maximal partitions](proofs/05-Partition.md)
6. [首次逆折 / First inverse fold](proofs/06-Inverse.md)
7. [完整整拆与覆盖 / Complete splitting and coverage](proofs/07-Splitting.md)
8. [构造与无符号恢复 / Construction and recovery](proofs/08-Recovery.md)
9. [二元码、点对方程与等价 / Codes, pair equations and equivalence](proofs/09-Pairs.md)

<a id="verify"></a>

## 复跑 / Reproduce

首次独立构建可在本目录运行下列命令，需要 elan、Git、Python 3.10 以上及网络。两个 Lean 工程各自定义同名库，请在对应子目录内分别运行。已有主工程依赖时，也可直接采用[仓库首页的复用命令](../README.md#verify)。

For a standalone build, run the following commands here with elan, Git, Python 3.10 or newer and a network connection. The two projects define libraries of the same name. Build each in its own directory. To reuse dependencies from the main project, follow the [repository instructions](../README.md#verify).

```sh
lake exe cache get
lake build
python3 -B verify.py
```

### 离线核验 / Offline verification

在本目录运行，使用 Python 3.10 以上、Lean 4.19.0、已编译的 mathlib v4.19.0 及依赖。核验脚本不下载文件。若现有缓存只有 Mathlib.Tactic 的依赖，脚本会在新工作目录复制上游对象并由 mathlib 原始源码补编 Sym.Card 所需模块。本地精简缓存需约 2 GB 额外空间。所有项目模块均从源码重建，随后核对公理、执行内核重放并复查输入散列。

Run in this directory with Python 3.10 or newer, Lean 4.19.0 and built mathlib v4.19.0 with its dependencies. The verifier works offline. If Sym.Card is missing from a Mathlib.Tactic cache, upstream objects are staged in the new work directory and the extra modules are compiled from mathlib source. The local reduced cache uses approximately 2 GB extra space. Every project module is rebuilt before the axiom checks, kernel replay and final input hash check.

```powershell
python -B .\verify.py --lean 'PATH_TO_LEAN_EXE' --mathlib 'PATH_TO_MATHLIB_4_19_0' --work 'SCRATCH_DIRECTORY' --jobs 3
```

### 样本与有限检查 / Examples and finite checks

[下载全部 178 个带号代表 / Download all 178 signed representatives](examples/Tarannikov-Examples-20261214.zip) · [CSV](representatives.csv)

文件名中的 `h` 表示阶数，编号按树的规范写法排序。CSV 中 `L` 表示叶，`B` 和 `Q` 分别表示二叉、四叉节点。`sha256_tsv` 对应解压后各 TSV 文件的原始字节。计算环境采用 Python 3.13 和 NumPy 2.2.5。

In the filenames, `h` denotes the order. The index follows the canonical tree notation. In the CSV, `L` is a leaf, `B` a binary node and `Q` a four-way node. Compare `sha256_tsv` to the raw bytes of each extracted TSV file. The finite checks used Python 3.13 and NumPy 2.2.5.

可选数值核对使用 NumPy 和启用断言的 Python。第一条命令覆盖全部有限检查。第二条命令将前六阶的 178 个代表输出到新的目录。每行是十进制二元向量和符号，两列用制表符分开。生成器拒绝覆盖同名样本。CSV 中的分解数按手证的 $`3^b`$ 预测。枚举对象是树，未穷举一般谱。

Optional numerical checks require NumPy with Python assertions enabled. The first command runs all finite checks. The second writes 178 representatives for orders zero through five into a new directory. Each TSV row contains a binary vector encoded as a decimal integer and its sign. The exporter refuses to overwrite a sample. The CSV split counts use the written formula $`3^b`$. This enumerates trees only.

```powershell
python -B .\check_all.py
python -B .\check_models.py --examples 'NEW_SAMPLE_DIRECTORY'
```

[有限检查日志 / Finite checks](finite-checks.txt) · [逐项 Lean 核验 / Lean verification](verification.txt) · [复核意见与处理 / Review and resolutions](REVIEW.md)
