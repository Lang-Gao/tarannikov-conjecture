# 复核记录及证明边界 / Verification and scope

2026-12-14 · [总览 / Overview](README.md) · [Lean](verification.txt) · [有限检查 / Finite checks](finite-checks.txt)

## 中文

### 1. 独立复核

使用 `gemini-4-neon-high`。三次有效复核均返回该模型标识和 `SUCCESS`。首次尝试从标准输入送稿，模型未收到长稿，已排除。后续使用内联数学文本。审稿只覆盖送审材料，Gemini 没有执行 Lean。各轮答复针对当时的稿本，以下列出最终处理。

| 轮次 | 审查内容 | 意见与处理 |
|---|---|---|
| 结构 | 基础界、终止态、分割、首次逆折、完整整拆 | 未报告致命缺口或循环。第 4–7 章补入中心正号、公共法向、混合情形四种交叉配对、末端预算、恒正胞元替换和压缩后的等价约定。四点商的符号只需为单位值，已去掉过强的仿射字符断言。 |
| 公式 | 中心、峰值、取等构造、数表、带号码及部分 Lean 源码 | 旧摘录缺少另一条固定中心取等分类之必要性论证。本补充只主张固定中心、峰值的最大值和达到性，完整分类针对全局最大仿射秩。第 2 章明示指标与符号两种归一化。已加入允许任意重新编号的 `unlabelled_iff`。 |
| 修订与新增 | 第 2、8、9 章，第 4–7 章修订摘录和部分 Lean 声明及源码 | 未报告实质性逻辑漏洞或反例。已补入删去标签位的单射性、四叉节点非零方向恰落入两支、对角点对、零色计数和等价类与谱的双向对应。 |

### 2. 本地形式核验

Lean 4.19.0 和 mathlib v4.19.0。最后一次使用空目录和三个并行任务，补编六个上游依赖，重建 55 个项目模块。检查 89 份不同定理的公理报告，其中重点定理 80/80。报告仅使用 `propext`、`Classical.choice`、`Quot.sound` 的子集。内核重放通过 982 个常量。输出中另列有 528 项编译器数据和 8 项相同的重复声明。59 个输入文件的 SHA-256 已与交付源码逐一比对。最后一行输出为

```text
PASS (55 modules, 89 axiom reports, 421.2s)
```

公开版沿用主工程的 `.lake/verification` 作为默认输出目录。与本地研究版相比，59 个核验输入中仅 `verify.py` 的默认目录选择有改动。所有 Lean 源文件保持一致。上面列出的是公开版的独立复跑结果。

前两次开发构建在模块编译后被内核重放拒绝。54 模块版生成了部分递归辅助常量 `Tarannikov.Branch.count._unsafe_rec`，已在递归定义上显式标记 `noncomputable`。55 模块初版的 `PairColour` 与 `GraphReach` 出现归一化后同名的私有证明 `_proof_1`，改为显式等式推演。两项修复都保留了检查强度。`KernelReplay.lean` 与原 38 模块版逐字节相同。

中心和峰值公式、取等构造、全局极值的二元码与四点双向刻画、未编号等价、树的实现与区分、树数递推和五阶至少 155 类均已形式化。**从任一全局极值谱推出树形分解**依赖第 4–7 章手证。`count_if_exhaustive` 显式要求 `Exhaustive h`，没有把该条件作为新公理导入。

### 3. 有限计算

八项脚本均通过。固定中心测试覆盖 $`h=0`$ 至 $`6`$ 共 134 组参数，其中 31 组直接做 Walsh 变换。小维测试遍历至多四元的 65,814 个布尔符号函数。另有首次与二次逆折样本、终止分割和局部反例检查。

第 0 至 5 阶共 178 棵树逐例生成带号坐标、计算仿射秩，核对所有非零差的带号自相关，再仅由无符号支撑恢复树。另检验了调坏符号、重复点和错误秩三种负例。代表列表和文件校验值见[目录](representatives.csv)。有限计算不能替代一般覆盖性证明。

## English

### 1. Independent review

Three substantive reviews reported model `gemini-4-neon-high` and status `SUCCESS`. An earlier attempt to send a long draft through standard input failed to convey the text and was discarded. The subsequent reviews used inline mathematical material. They covered the submitted excerpts only. Gemini did not run Lean. The responses concern successive drafts.

| Round | Material | Findings and resolutions |
|---|---|---|
| Structure | Basic bound, terminal rows, partitions, first inverse fold, complete splitting | No fatal gap or circularity was reported. Chapters 4–7 now clarify the positive centre, common normal, all four cross pairings, terminal budget, positive cell replacement and equivalence after compression. The four-point quotient needs unit signs only. An overly strong affine-character claim was removed. |
| Profiles | Centre and peak, attainment, table, signed codes and selected Lean sources | An earlier excerpt omitted necessity for a separate fixed-centre equality classification. This supplement states the sharp values and attainment at prescribed centre or peak. It classifies spectra at the global affine maximum. Chapter 2 distinguishes indicator and sign normalizations. The new `unlabelled_iff` allows arbitrary reindexing. |
| Revisions and additions | Chapters 2, 8 and 9, revised passages from Chapters 4–7 and selected Lean statements and sources | No substantive gap or counterexample was reported. We clarified injectivity after removing a label, the two branches realizing a nonzero root direction in a quartet, diagonal pairs, the zero colour and the correspondence between packets and spectra. |

### 2. Local formal verification

Lean 4.19.0 and mathlib v4.19.0. The clean three-job run compiled six upstream dependencies and rebuilt 55 project modules. There were 89 distinct axiom reports including 80/80 required theorems. The reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. Kernel replay passed for 982 constants, with 528 compiler data entries skipped and eight identical repeated declarations. All 59 SHA-256 input hashes were matched against the delivered sources. The run took 421.2 seconds.

The public verifier defaults to `.lake/verification` in the project, following the main package. Of the 59 verification inputs only the default directory selection in `verify.py` changed from the local research copy. All Lean sources are identical. The result above is from a fresh run of this public version.

Kernel replay rejected two development builds after compilation. The 54-module build emitted a partial helper `Tarannikov.Branch.count._unsafe_rec`. The recursive definitions now explicitly use `noncomputable`. In the first 55-module build a private `_proof_1` in `PairColour` collided after normalization with a declaration in `GraphReach`. An explicit equality proof removed that collision. Both fixes retain the original checks. The replay program is byte-identical to the one in the 38-module package.

The sharp profiles and attainment, code and four-point equivalences for global extremizers, unlabelled equivalence, construction and distinction of trees, tree recurrence and the order-five lower bound of 155 are formalized. **Coverage of arbitrary global extremizers by trees** uses the written proof in Chapters 4–7. The theorem `count_if_exhaustive` takes `Exhaustive h` as an explicit hypothesis. No coverage axiom is introduced.

### 3. Finite checks

Eight scripts passed. The centre check covers 134 parameters from order zero to six, with 31 direct Walsh transforms. Small-dimensional checks cover all 65,814 sign functions on at most four variables. Other checks include first and second inverse-fold samples, terminal partitions and local obstructions.

For all 178 trees at orders zero through five, we generated signed coordinates, computed affine rank, checked signed autocorrelation at all nonzero differences and recovered the tree from the unsigned support. Negative controls corrupted a sign, duplicated a point or specified a wrong rank. See the [catalogue and file hashes](representatives.csv). Finite checks alone do not imply coverage.
