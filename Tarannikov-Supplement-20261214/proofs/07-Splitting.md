# 极值谱的完整分解 / Complete splitting at equality

[总览 / Overview](../README.md) · [中文](#zh) · [English](#en)

<a id="zh"></a>

## 中文

### 1. 结论及依赖

令 $`m=2^h`$，$`G`$ 为有限二元向量空间。整数行 $`B:G\to\mathbb Z`$ 的未归一 Walsh 变换 $`g_B`$ 处处为 $`\pm m`$。令 $`B_0=c>0`$，压缩到支撑的线性张成，维数记作 $`r`$。称 $`B`$ 取等，若

```math
 r+c=2m-1.
```

这里引用[整数秩界](01-Foundation.md)、[终止等号态](04-Terminal.md)、[最大法向秩的树分类](05-Partition.md)及[首次逆折分类](06-Inverse.md)。它们的证明均独立于本稿。全阶秩界自身已有 Lean 核验，本稿为更强的手证。

**定理 A。** 任一取等整数行都能把整个频域划分为 $`m`$ 个余维 $`h`$ 的仿射胞元，每个胞元上 $`g_B/m`$ 都是仿射字符。可以同时指定任意一组互不相交的、$`g_B=+m`$ 的余维 $`h`$ 胞元作为分割中的成员。逆变换给 $`m`$ 张带号 $`m`$ 点平面的和。

**定理 B。** 普通单位谱达到最大仿射秩 $`2m-2`$ 时，物理支撑恰由 $`m`$ 张互不相交的带号 $`m`$ 点平面构成。压缩到支撑的 $`(2m-2)`$ 维仿射张成后，在物理仿射换元、整体常号和字符调号的等价下，它们由根到每叶加权深度为 $`h`$ 的无序二叉、四叉树精确分类。二叉边权一，四叉边权二。任一带号 $`m`$ 点平面都能纳入某完整分解。因此 $`h\ge1`$ 时每个普通极值谱都有大小 $`m`$ 的真超平面截面，且不可能完全不可整拆。

为证明定理 A，先证明一个较强的逐轴命题。对 $`p\ne0,\ B_p\ne0`$，限制到 $`\chi(p)=\mathrm{sgn}\,B_p`$，在商中得到配准折叠。若秩恰降一，称 $`p`$ 为**自由轴**，即[直接证明](01-Foundation.md)的 $`d_p=0`$。于是 $`|B_p|=1`$，中心增一，仍取等。写 $`s=m/2`$（$`m\ge2`$），按[终止态引理](04-Terminal.md)，取等行的中心至多 $`s`$，恰在 $`c=s`$ 时没有自由轴。

> **逐轴命题 $`P(c)`$。** 任一中心为 $`c`$ 的取等行，每一自由轴 $`p`$ 都属于一条线性切 $`\ell(x)=1`$，其上平方和为 $`m`$。

本稿的切均为物理标签条件。若某切平方和为 $`m`$，其变换为两个 $`\pm m`$ 的半差，只能取 $`0,\pm m`$。由[首次逆折第 2 节](06-Inverse.md)的质量间隙，它恰是一张符号为仿射字符的 $`m`$ 点平面。写支撑为 $`a+K`$，$`\ell(a)=1,\ell(K)=0`$。沿其中任一点折叠，在 $`H=\ker\ell`$ 上得到同一行，因为折入项始终为 $`\chi_\rho 1_K`$，$`\rho`$ 是该平面的符号斜率。因此一旦其中一点是自由轴，则各点都是，称之为**自由切**。单凭质量等于 $`m`$ 不足以保证自由。

### 2. 恒正胞元与自由切的分离

**引理 1。** 取等行上不可能有余维 $`k<h`$ 的恒正胞元（即 $`g_B=+m`$）。若 $`Z`$ 是余维 $`h`$ 的恒正胞元，法空间为 $`T`$，而 $`\ell=1`$ 是自由切、支撑为 $`a+K`$，则

1. $`Z`$ 与该切变换的支撑 $`S`$ 不交。
2. $`\ell(T)=0`$，而且 $`T\ne K`$。

**证明。** 余维 $`k`$ 恒正胞元的提取是 $`x\chi_\rho1_T`$，$`x=m/2^k`$。删除它，再在同一频率胞元放入新私有空间中幅 $`x`$ 的齐次化极值谱，物理上张量 $`\chi_\rho1_T`$。该谱有独立标签位，支撑不含零，线性秩 $`2x-1`$，见本章附注和[基础构造](01-Foundation.md)。新支的纤维差恢复整个 $`T`$，故旧支撑秩被保留，又增加 $`2x-1`$。中心变为 $`c-x`$。若 $`x>1`$，则 $`2x-1+|c-x|-c\ge x-1>0`$，违反整数秩界。

在 $`S`$ 上，切变换与 $`g_B`$ 相等，因为它是 $`g_B`$ 与平移值的半差，非零即饱和。若 $`S`$ 与 $`Z`$ 相交，两个逆提取的内积严格为正，故在 $`T\cap(a+K)`$ 有同号点 $`q`$。沿自由轴 $`q`$ 配准限制时整个 $`Z`$ 都在所选半区内。它在取等商中变为余维 $`h-1`$ 恒正胞元，矛盾。若 $`\ell(T)\ne0`$，则 $`Z`$ 及 $`Z+\ell`$ 不交且均恒正，因为 $`Z`$ 上切变换为零。二者的并又是余维 $`h-1`$ 恒正胞元，故 $`\ell(T)=0`$。最后若 $`T=K`$，则沿 $`a`$ 配准折叠，$`S,Z`$ 都与该频率半区横截，二者各成为余维 $`h`$ 的恒正胞元。确实 $`a\notin K`$，在 $`S`$ 上 $`g_B=mB_a\chi(a)`$。二者仍平行且不交。在二元空间中，两张同法空间 $`K`$ 的互异陪集的并是余维 $`h-1`$ 的仿射胞元，因为只须向共同方向空间增加一个连接两陪集的向量。再得矛盾。证毕。

**关于环境压缩。** 若原行的支撑张成真子空间，原频域的指定恒正胞元投到该子空间的对偶仍恒正。若余维从 $`h`$ 严格下降，便违反引理 1 的第一段。故原胞元恰为压缩后胞元的完整原像，定理 A 中的指定结论也适用于未压缩的原环境。

**移回规则。** 沿一条自由切折叠后，原切在商中变成一个恒正胞元的提取 $`\chi_\rho1_T`$。反向操作把这张中心平面移到一个新标签 $`q+T`$，并允许常号。由引理 1，商中所有自由切都可原样移回，只需把它们的线性位延拓成在 $`q`$ 取零。所得切仍自由。的确，若在商中沿切上一点 $`j`$ 正折，秩仅降一。移回后先折 $`j`$ 再折 $`q`$ 得同一双商，$`q`$ 的系数在第一折后不变，因为 $`j`$ 的切消去 $`q`$ 而 $`q+T`$ 不碰该切。故第一折后秩比双商恰大一。

**交换规则。** 设 $`B`$ 中心 $`c`$，沿自由 $`p`$ 正折得 $`A`$。若 $`A`$ 的一条自由切拉回 $`B`$ 后仍只有平方质量 $`m`$，则只要已知 $`P(c+1)`$，便能在 $`B`$ 中找到经过 $`p`$ 的自由切。具体地，取商切上 $`j`$ 的唯一占用原像 $`q`$，则 $`B_{q+p}=0`$，在配准调号下 $`B_q=A_j`$。沿 $`q`$ 正折后 $`p`$ 仍为单位，再折 $`p`$ 等于 $`A`$ 沿 $`j`$ 正折。双商的秩是 $`r-2`$，故 $`q`$ 自由，第一次折后 $`p`$ 也自由。按 $`P(c+1)`$，$`p`$ 在该商中有自由切。因 $`p`$ 在原 $`q`$ 切的零侧，移回规则把这条经过 $`p`$ 的自由切保留在 $`B`$ 中。唯一原像来自平方和 $`m`$ 已由商的 $`m`$ 个非零桶用尽。

### 3. 下降归纳的通用步骤

假设 $`c+2<s`$ 且 $`P(c+1),P(c+2)`$ 均已知。任取 $`B`$ 的自由轴 $`p`$。乘字符使 $`B_p=1`$，沿 $`p`$ 正负两折记 $`A,C`$，中心分别为 $`c+1,c-1`$。两行逐点同奇偶。$`A`$ 有自由切，写为 $`e+T`$ 上的单位平面，切线性位的核记为 $`H`$，$`|T|=m`$。对每个 $`t\in T`$，$`A`$ 沿 $`e+t`$ 配准折叠得到 $`H`$ 上**同一**取等行 $`D`$，中心 $`c+2`$。在 $`C`$ 中沿同一轴配准，令

```math
 F_t(w)=C(w)+\epsilon_t C(w+e+t),\qquad
 \epsilon_t=\mathrm{sgn}\,C(e+t),\qquad w\in H .
```

该符号有定义，因为该系数为奇数。$`F_t`$ 与 $`D`$ 同奇偶。取 $`D,F_t`$ 两支逆合，在 $`H`$ 和 $`H+p`$ 分别放半和与半差，得到整数平谱。其秩至少为 $`\dim H=r-2`$，中心为 $`c+(1+|C(e+t)|)/2`$。秩界只容两种情形。

* 若 $`|C(e+t)|=3`$，逆合秩恰为 $`\dim H`$。其线性张成投到 $`H`$ 为同构，故支撑在一张线性图上，$`F_t`$ 是 $`D`$ 乘一个字符。
* 若 $`|C(e+t)|=1`$，逆合的中心为 $`c+1`$ 且 $`p`$ 处系数为一。秩恰为 $`\dim H+1`$，所以取等，$`p`$ 自由。由 $`P(c+1)`$ 得到一条经过 $`p`$ 的自由切。沿 $`p`$ 再折成 $`D`$，所以 $`F_t`$ 是 $`D`$ 减两倍某个恒正胞元提取，随后乘一个字符。这里的字符只来自线性补空间的选择。

由 $`P(c+2)`$，$`D`$ 有自由切 $`\ell=1`$，支撑为 $`J=j+K`$。由引理 1，$`\ell(T)=0,\ K\ne T`$。$`A`$ 由 $`D`$ 移回一张法空间为 $`T`$ 的恒正胞元，所以此切延拓 $`\ell(e)=0`$ 后在 $`A`$ 中仍自由。对所有 $`t`$，引理 1 也保证 $`F_t`$ 在 $`\ell=1`$ 上的限制是 $`D`$ 该切乘一个字符。因此在该半区内，设 $`f(w)=C(w),\ b(w)=C(w+e)`$，则

```math
 f(w)+\epsilon_t b(w+t)=0\quad(w\notin J),\qquad
 f(w)+\epsilon_t b(w+t)\in\{-1,1\}\quad(w\in J). \quad(1)
```

$`b`$ 为偶数数组。$`T`$ 在该半区的每个陪集都有一点 $`w\notin J`$，因为 $`K,T`$ 等大且不同。因此在整陪集 $`b(w+t)=-\epsilon_t f(w)`$。若某陪集上 $`b\ne0`$，则该外点的 $`|f(w)|\ge2`$。对任一 $`u\in T`$ 把 $`w+u`$ 代入 (1)，有

```math
 F_t(w+u)=f(w+u)-\epsilon_t\epsilon_{t+u}f(w).
```

左端只能在 $`[-1,1]`$ 内，故 $`\epsilon_t\epsilon_{t+u}`$ 与 $`t`$ 无关，否则两值相差至少四。于是 $`\epsilon`$ 是仿射字符，$`b`$ 在全部 $`T`$ 陪集上按同一斜率变化。

但 $`b`$（在半区外补零）的 Walsh 幅至多 $`m`$，因为它是 $`C`$ 的两次物理切取再平移，每次切取都是变换的半和或半差。消去 $`T`$ 字符并商去 $`T`$ 后变换幅至多 $`m/|T|=1`$。反演使每个商系数绝对值至多一，而它们全偶，故 $`b=0`$。于是 $`C`$ 在延拓切上的支撑正好是 $`J`$，系数均为单位，与 $`A`$ 同平方质量。$`B`$ 的拉回切平方质量为两支的均值 $`m`$，依交换规则得 $`P(c)`$。

本步需要 $`D`$ 有自由轴。以下单独处理 $`c=s-1,s-2`$，不对终止态假设有自由轴。

### 4. 已有完整整拆时的自由轴

设取等行有完整分解。各逆提取均为一张 $`m`$ 点仿射平面，系数是单位仿射字符。写叶方向为 $`T_i`$，$`W_N=\sum_iT_i`$。设 $`a`$ 张平面含零，则 $`a\ge c`$。由胞元法向计数

```math
 2m-1-c=r\le\dim W_N+m-a\le m-1+m-c .
```

故处处取等，含零的 $`c`$ 张平面在零取正，对应恒正胞元。其余 $`m-c`$ 张的标签模 $`W_N`$ 线性独立，称为标号叶。选补空间，使第 $`i`$ 张标号叶位于 $`e_i+T_i`$，每个 $`e_i`$ 为独立坐标。全体频率胞元的示性函数和为一，故

```math
 \sum_{\mathrm{all\ leaves}}\chi_{\rho_i}1_{T_i}=m\delta_0 . \quad(2)
```

若 $`0\ne p\in W_N`$ 占用，$`B_p`$ 仅来自含零叶。由 (2) 有某标号叶的 $`T_i`$ 含 $`p`$ 且 $`\chi_{\rho_i}(p)=-\mathrm{sgn}\,B_p`$。该叶的独立标签位就是 $`D_p`$ 的非零见证。因此自由轴都在标号叶中，由独立标签切出，逐轴命题成立。[首次逆折分类](06-Inverse.md)给出中心 $`s-1`$ 的完整分解，故已有 $`P(s-1)`$。$`m=2`$ 时只有终止态。

中心为 $`s-1`$ 时，有 $`s+1`$ 张标号叶。它们的法空间张成整个 $`W_N`$，因为由 (2) 其余中心部分为 $`m\delta_0`$ 减去标号叶对应的右移前数组。按[极大分割树](05-Partition.md)，所有叶按最末一个节点分成二叶组或四叶组。这里须注意，一个二叉节点如果有一子是叶，另一子也是叶，因为加权深度相同；四叉节点亦然。叶子恰都是各自最后一个节点的全部子女。

每个末端二叶组至少有一张标号叶，每个末端四叶组至少两张，否则最后节点的独立一维或三维法向空间无法由标号叶张满。下限合计 $`s`$。因此恰有一个特殊组，多出一张标号叶，或者二叶全有标号，或者四叶中三张有标号。特殊组中**每张标号叶都是自由切**。沿其中任一点配准折叠，其他标号叶仍分别占独立标签，纤维差仍张成 $`W_N`$。四叉时留下的任两个不同法平面已张满该三维空间。故秩恰降一。

普通末端组可统一写成两位私有行。普通二叶组在母胞元上，选择器一侧取常号 $`+1`$、另一侧取标号字符乘常号。它是两位 bent 行。普通四叶组的两个标号胞元是三维空间中两条异向不交线。它们的法平面交于一个非零方向，在该方向上两胞元赋值相反。先按此方向二分，在每个半区内，标号叶用一条新方程，另一半区域一律为 $`+1`$。两条新方程的方向模公共方向独立，因此可把该普通四叶组重写为两个普通二叶组。此操作不改变原变换。

### 5. 最后一个基例的公共预算

证明 $`P(s-2)`$，只需 $`s\ge4`$。设 $`B`$ 中心 $`s-2`$，$`p`$ 自由，配准后两支 $`A,C`$ 分别有中心 $`s-1,s-3`$。由[首次逆折分类](06-Inverse.md)，$`A`$ 非中心取 $`0,\pm1`$ 且有第 4 节的分解。对 $`x\ne0`$ 置

```math
 e_x=(C_x^2-A_x^2)/4\ge0,\qquad \sum_{x\ne0}e_x=s-2 . \quad(3)
```

一条商切有污染指其中 $`e`$ 总和为正。由第 2 节交换规则，只要有一条原来自由的切没有污染即得经过 $`p`$ 的结论。以下对特殊组的指定自由切全部有污染作反证。

以下预算只要求两条切 $`X,Y`$ 在 $`A`$ 上各有 $`m`$ 个单位点、支撑不交且都有污染。此处无需它们自由，因而也适用于第 6 节的普通分量。每条切代价至少 $`s/2`$，因为拉回 $`B`$ 的平方质量是 $`m`$ 加两倍代价，变换取 $`0,\pm m`$，有污染时质量至少 $`3m/2`$。总预算小于 $`s`$，故交集有正代价。拉回交集的变换是 $`s`$ 的倍数，非空时平方质量至少 $`s`$，故交集代价至少 $`s/2`$。详见[首次逆折第 2 节](06-Inverse.md)。取两位作坐标，在其公共核的频率上讨论 $`C`$ 的四个部分。记双命中部分的物理行为 $`H`$，两个独占部分为 $`F_1,F_2`$，并用帽号表示对公共核的变换。记相应代价为 $`e,e_1,e_2`$。标签代表可按直和选定。则

```math
 \|H\|_2^2=4e,\quad\|F_i\|_2^2=2s+4e_i,\quad
 \widehat H\in\{0,\pm s\}. \quad(4)
```

确实，四点反演使各项均为 $`s`$ 的倍数，$`H`$ 全偶且 $`\|H\|_1\le2e<2s`$。令 $`\mathcal Z`$ 为 $`\widehat H`$ 的支撑。在 $`\mathcal Z`$ 上四项均为 $`\pm s`$，在其余地址至多一项非零，绝对值 $`2s`$。故 $`e_i\ge e-s/2`$。由 (3) 得 $`3e-s\le s-2`$，所以 $`e<3s/4`$。$`H/2`$ 为整数行，平方和 $`e`$，变换为 $`0,\pm s/2`$，由小质量间隙得

```math
 e=s/2,\qquad |\mathcal Z|/|\text{公共核}|=2/s . \quad(5)
```

$`H/2`$ 为一张带号 $`s/2`$ 点仿射平面，$`\mathcal Z`$ 为相应的仿射胞元。

**独占部分的峰值检验。** 只要 $`e_i<s/4`$，则 $`F_i`$ 的变换在 $`\mathcal Z`$ 外全为零，$`e_i=0`$。若在外部达到 $`2s`$，用峰的字符和符号调制原 $`m`$ 个奇位置的平面，得单位行 $`P`$。平面外全为偶数，故外部绝对质量至多 $`2e_i`$。因此

```math
 \langle F_i,P\rangle\ge 2s-2e_i,\qquad
 \|(F_i-P)/2\|_2^2\le 2e_i\lt s/2 .
```

整数行 $`(F_i-P)/2`$ 的变换为 $`s/2`$ 的倍数，所以必须为零。这与 $`\mathcal Z`$ 上 $`|\widehat F_i|=s`$ 矛盾。无外峰后由 (5) 和 Parseval 得 $`e_i=0`$。这个检验也适用于下面把三个标签位全部固定的情形，只需在 $`\mathcal Z`$ 上模为 $`s`$，外部为 $`0,\pm2s`$ 且 $`\mathcal Z`$ 的密度为 $`2/s`$。

### 6. 特殊二叶组不可能全部污染

设两张特殊标号叶的独立位为 $`x,y`$。两叶共同法空间 $`T`$ 上的冲突位记为 $`b`$，取为该末端二叉节点的方向的对偶坐标，消去所有其他节点及标号。于是私有三位 $`(x,y,b)`$ 在两叶取

```math
 100,\ 101,\ 010,\ 011 ,
```

各承载 $`s`$ 个单位点，均在母法空间 $`T_0`$ 上，$`|T_0|=s`$。其他叶在三位上取 $`000`$。各叶内沿 $`T_0`$ 的字符相同。六切

```math
 (x,y),\qquad (b,b+x+y),\qquad (b+x,b+y)
```

分成三组，每组在 $`A`$ 中互补地切开两叶。各切是带号 $`m`$ 点平面，其中每个点均是自由轴，所以六切都自由。假设全部有污染。

三组的双命中分别取 $`\{110,111\},\{001,111\},\{001,110\}`$。由 (5)，这三个非零偶区（即 $`x+y=0`$ 的非零模式）各有代价 $`s/4`$。总计 $`3s/4`$，当 $`s=4`$ 时已超过预算 $`s-2`$，直接矛盾。以下 $`s\ge 8`$，其他区域总计至多 $`s/4-2<s/4`$。于是三组的每个独占部分都适用峰值检验，代价全为零。特别地，四个奇区各自只在 $`T_0`$ 上有单位，所有六切代价都为 $`s/2`$。

把普通组按第 4 节化成 $`s-1`$ 个独立的两位分量。其余祖先坐标的物理空间记为 $`W_0`$，包括 $`T_0`$。每个普通分量的三条纯标签各有一条 $`s`$ 点单位纤维，位于其母法空间上。固定 $`W_0`$ 和全部普通分量的频率，写三个非零偶区的变换为 $`H_1,H_2,H_3`$。它们各自模至多 $`2(s/4)=s/2`$，且每两个的和与差都在 $`0,\pm s`$ 中，由相应的双命中反演即得。因此三者在同一区域同时非零，均取模 $`s/2`$，由 Parseval 该区域密度为 $`4/s`$。

取第一组 $`x,y`$。在上述区域，双命中两个偶项的和与差恰一个有模 $`s`$，另一个为零。两个独占部分在前一种 $`b`$ 频率模为 $`s`$，在后一种频率为零。区域外都为零。反演 $`b`$ 得四个奇区的变换恰在上述区域各有模 $`s/2`$。它们仅依赖 $`W_0`$ 的频率，故该区域来自 $`W_0^*`$ 中密度 $`4/s`$ 的集合。

若普通分量的一条私有切有污染，它与特殊组六切的每一条均在 $`A`$ 上无共同支撑，故都要有代价 $`s/2`$ 的交集。它必须命中上述三个偶区的每个有权桶。于是每个普通分量的有权桶只可用一种非零私有坐标，因三条非零线性位不可能全命中同一点。在每个普通分量选另一个非零标签，若无污染则任取。该纯项没有污染，且不会出现在任何其他非零项的该分量坐标中。

这些选定纯项的 $`W_0`$ 频率支撑两两不交，也与奇区的活动集不交。事实上，在每个普通分量选一条消去可能污染坐标、命中选定纯项的切（若无污染只需命中选定项）。恰有两个纯项在其一侧，其系数只依赖 $`W_0`$ 的频率；它们与另一分量所选侧的两个纯项相加，四个结果各有唯一来源。与任一奇区纯标签相加也只有一对来源，因为所有奇区只含该特殊私有标签。平方恒定的 Walsh 恒等式遂迫使相应乘积为零。每个选定纯项在物理上有 $`s`$ 个单位点，故由 Cauchy 与 Parseval，活跃密度至少 $`1/s`$。这样总密度至少

```math
 (s-1)/s+4/s>1,
```

矛盾。

### 7. 特殊四叶组不可能全部污染

特殊四叉组的三张标号叶由三个独立位 $`x_1,x_2,x_3`$ 切出。它们的法空间写作

```math
 T_i=U\oplus L_i,\qquad |U|=s/2,\qquad L_i\le V,\qquad
 \dim L_i=2,\quad\dim V=3.
```

$`U`$ 是祖先法空间。$`L_i`$ 是该节点三条不同频率线的法平面。三条线方向独立，因为全部四条方向互异且异或和零。任三方向之和等于余下一条，非零。由此 $`T_i\cap T_j`$ 有维 $`h-1`$，三者交恰为 $`U`$。

假设三切均污染。任两切交代价至少 $`s/2`$。在有权桶中条件 $`x_i=1,\ x_j+x_k=1`$ 与 $`x_j=x_k=1`$ 不交；前者若非空，双截面估计也给至少 $`s/2`$，矛盾。轮换知双命中必三命中。故 $`C`$ 在三位只有 $`000`$、三个单位标签和 $`111`$。记后四个非恒私有项的物理数组为 $`F_1,F_2,F_3,H`$（$`H`$ 为三命中），相应预算为 $`e_1,e_2,e_3,e`$，变换取遍三位公共核。

$`H`$ 全偶且 $`\|\widehat H\|_\infty\le 2e<2s`$。在 $`\widehat H`$ 非零时，平方恒定中 $`111`$ 处的系数迫使零标签项消失。其余三项与 $`\widehat H`$ 组成仿射四点。四个标签异或和零，任意三者独立，故由四点 Walsh 反演，或把一个标签移至零后反演，四项必全为 $`\pm s`$ 且积负（单项情况与 $`0<|\widehat H|<2s`$ 矛盾）。在 $`\widehat H=0`$ 时只剩常数和三个互相独立的单字符，所以至多一项非零，模为 $`2s`$。

由此第 5 节的预算和峰值检验逐字适用。具体地，$`e_i\ge e-s/2`$，$`e<(2/3)s`$，所以 $`e=s/2`$。$`H/2`$ 是一张带号 $`s/2`$ 点平面，方向记为 $`R`$，其变换支撑为胞元 $`\mathcal Z`$。三个独占项的额外预算之和小于 $`s/2`$，至少两个小于 $`s/4`$。令它们为第一、二项。峰值检验迫使 $`e_1=e_2=0`$，它们在物理侧只占原来的 $`T_1,T_2`$，符号可以改变。这里把标签代表选在各叶的支撑内。

在频域，每个 $`\mathrm{supp}\,\widehat F_i`$（$`i=1,2`$）恰为 $`\mathcal Z`$，而 $`F_i`$ 支撑在 $`T_i`$，故该胞元在 $`T_i^\perp`$ 的平移下不变，$`R\subset T_i`$。在 $`\mathcal Z`$ 上，$`\widehat F_i/s`$ 的符号函数经平移到线性空间后，是依赖于 $`T_i/R`$ 两位的非退化二次符号。确实，先消去 $`R`$ 的共同字符，物理四项在 $`T_i/R`$ 上各为单位，四个变换值各为 $`\pm2`$，其符号积必为负。二位符号积负等价于其二元指数的混合二次项系数为一。

取 $`T_1/R=\langle a,b\rangle,\ T_2/R=\langle a,d\rangle`$。$`a,b,d`$ 独立。把它们视作 $`\mathcal Z`$ 上的线性坐标（固定仿射原点）。前两项的指数二次部分分别为 $`ab,ad`$。$`\widehat H/s`$ 在 $`\mathcal Z`$ 上为仿射字符，所以由四项符号积负，$`\widehat F_3/s`$ 在该胞元的指数二次部分为

```math
 a(b+d).
```

这仍是秩二二次项。因此 $`1_{\mathcal Z}\widehat F_3`$ 的逆变换是一个仅在某张 $`m`$ 点仿射平面上取 $`\pm1`$、其余为零的整数数组。该平面的方向为 $`R\oplus\langle a,b+d\rangle`$。符号沿 $`R`$ 按共同字符变化，去掉这个字符后在四点商上是 bent 符号。后面的减法只需要整数性和平方和。反演时去掉线性项只造成平移，胞元法空间 $`R`$ 给复制，四个局部逆系数绝对值为 $`s/(2|R|)=1`$。余下部分是整数行，平方和 $`4e_3<2s`$，变换为 $`0,\pm2s`$，只可能为零。

于是 $`F_3`$ 也恰占原 $`T_3`$（由同奇偶），且 $`R\subset T_3`$，从而 $`R=U`$。上式给出第三个方向平面 $`T_3/R=\langle a,b+d\rangle`$，它含前两者的共同非零向量 $`a`$。三者在模 $`U`$ 后交为零，矛盾。这完成四叉型。

二叉和四叉均有至少一条未污染的特殊自由切。由交换规则，$`P(s-2)`$ 得证。第 3 节降归纳得到所有 $`P(c)`$。低阶 $`m=1`$ 由 Parseval，$`m=2`$ 已终止，$`m=4`$ 的唯一非终止正中心是 $`s-1`$，均不需要第 5–7 节。

### 8. 同时保留指定的恒正胞元

在任意正中心取等行上，给定一族两两不交的余维 $`h`$ 恒正胞元。每次取自由轴，由 $`P(c)`$ 获得自由切，沿它配准折叠。原有胞元的法向均被切位消去，且胞元均不交于自由切的频率支撑。以切位的核为商代表，折叠只是把自由切对应的胞元改成恒正。原指定胞元完整保留，余维不变，并将新改成恒正的胞元也加入指定族。逆向时，若指定族包含在某完整分割中，就把新加入那一块的符号改成相应的新位字符乘常号，其余块不变。这样能恢复原行，且原指定族仍是完整分割的成员。

只需在终止商嵌入指定族。沿用[终止态](04-Terminal.md)，$`s`$ 个胞元 $`Z_i\subset W^*`$ 法空间大小 $`s`$，$`\dim W=s-1`$。在每个 $`Z_i`$ 上，归一变换只依赖于独立的两位 $`V_i^*`$，四个点中三个为正，一个为负。

设一指定恒正胞元投到 $`W^*`$ 得 $`S`$，其法空间在私有坐标的投影秩为 $`q`$。则 $`S`$ 的余维为 $`h-q`$。若它触及 $`j`$ 个 $`Z_i`$，则

```math
 2^{q-1}\le j\le q .
```

左侧由密度。右侧因为每一触及的 $`V_i^*`$ 上，胞元的私有纤维必须避开那个负点，故其方向至少消去一个非零的 $`V_i`$ 位。这些位互相独立，而纤维方向是固定的。因此只有以下两种情况。

* $`q=1`$。投影为一个 $`Z_i`$，私有条件从三正一负中选一条全正二点线。该位在整个 $`Z_i`$ 上取固定值，因为反面的线含负点。余下的二点线上原符号为仿射字符。
* $`q=2`$。投影为两个 $`Z_i,Z_j`$ 的并，故它们平行且 $`T_i=T_j`$。在两个私有分量中各固定一位，取值是 $`S`$ 上的仿射函数。在本分量的半区上所取线必须全正，故取值恒定；在平行的另一半区上也恒定。由[树定理](05-Partition.md)，同法空间的对只可能是二叉节点的一对叶子，故这种配对之间不共享分量。

同一分量的两个全正二点线必相交。因此单支指定胞元排斥所有其他触及同支的指定胞元。对同一双支对的两个指定胞元，要在 $`Z_i`$ 上不交，只能在第 $`j`$ 个私有位上选两条互补线；在 $`Z_j`$ 上同理。这迫使两个胞元在两个分量上的斜率均相同，且在本分量选相同正线，在对面取互补值。至多有两个。若只给一个，翻转两个半区各自的对面位即可补出另一个，因为半区指示位在 $`S`$ 上是仿射函数。这样二者恰覆盖两个本地正半。余下两半各为余维 $`h`$ 的胞元，符号在其中为仿射字符。未指定的分量任选一正线二分即可。故整个指定族都能同时保留。逆折即得定理 A。

### 9. 普通单位谱的分类

普通单位谱平移一个支撑点至中心并定向，恰在秩最大时满足 $`r+1=2m-1`$。定理 A 给完整分割。各胞元提取 $`P`$ 与余部正交；逐点 $`P^2-PB\ge0`$ 使其为原数组的带号子集，故物理平面不交。应用[树分类第 5 节](05-Partition.md)即得定理 B。每个标号叶都是一条大小 $`m`$ 的物理切，$`h\ge1`$ 时至少有一张。完全分解数为 $`3^b`$，其中 $`b`$ 是两个子女均为叶的二叉节点数。

对整数行，定理 A 也有直接的构造逆。取上述最大法向秩分割，指定 $`c`$ 个胞元恒正，其余 $`m-c`$ 个各加一个独立标签位和任意常号。若后者法空间张成全部法向，则这些标号纤维的差恢复法向秩 $`m-1`$，支撑秩为 $`2m-1-c`$，因此取等。第 4 节说明每个取等整数行都能如此表示。这里没有断言整数行的标记树唯一。

**附注：引理 1 的替换。** 把余维 $`k`$ 恒正胞元以外的频率值沿新坐标复制。在该胞元上取幅值 $`x=2^{h-k}`$ 的达到例，其仿射秩为 $`2x-2`$，给每个支撑点再加一位共同的 $`1`$，得到线性秩 $`2x-1`$ 且避开零点的整数谱。把它与该胞元法空间上的单位字符作张量，变换在此恰有幅值 $`2^k x=m`$。每条新增纤维的差恢复所有旧法向，所以被替换掉的旧点仍在新张成里。新增的独立标签秩来自向新坐标的投影。

<a id="en"></a>

## English

### 1. Statements and dependencies

Let $`m=2^h`$ and let $`G`$ be a finite binary vector space. The integer row $`B:G\to\mathbb Z`$ has unnormalised Walsh transform $`g_B`$ everywhere equal to $`\pm m`$. Assume $`B_0=c>0`$ and compress to the linear span of the support, of dimension $`r`$. Call $`B`$ an extremizer when

```math
 r+c=2m-1 .
```

We use the [integer rank bound](01-Foundation.md), [terminal equality structure](04-Terminal.md), [tree classification at maximal normal rank](05-Partition.md) and [classification of the first inverse fold](06-Inverse.md). All four are proved independently of this note. The all-orders rank bound has been checked in Lean. The stronger results below are written proofs.

**Theorem A.** Every integer extremizer admits a partition of the entire frequency space into $`m`$ affine cells of codimension $`h`$, with $`g_B/m`$ an affine character on each cell. Any prescribed family of pairwise disjoint codimension-$`h`$ cells on which $`g_B=+m`$ can be included simultaneously in such a partition. Inversion expresses the row as a sum of $`m`$ signed $`m`$-point flats.

**Theorem B.** For an ordinary unit spectrum of maximal affine rank $`2m-2`$, the physical support is a disjoint union of $`m`$ signed $`m`$-point flats. After compression to the $`(2m-2)`$-dimensional affine hull of the support, up to physical affine transformations, overall sign and character modulation, the arrays are classified exactly by unordered trees of weighted depth $`h`$ from the root to each leaf. Binary branches have weight one and four-way branches have weight two. Any signed $`m`$-point flat in the array extends to a complete decomposition. Thus for $`h\ge1`$ each ordinary extremizer has a proper hyperplane cut of size $`m`$ and admits a proper integral split.

For Theorem A we first prove a stronger statement for individual axes. For $`p\ne0,\ B_p\ne0`$, restrict to $`\chi(p)=\mathrm{sgn}\,B_p`$, giving the aligned fold on the quotient. Call $`p`$ a **free axis** if the rank drops by exactly one, equivalently $`d_p=0`$ in the [direct proof](01-Foundation.md). Then $`|B_p|=1`$, the centre increases by one, and equality persists. Write $`s=m/2`$ for $`m\ge2`$. By the [terminal lemma](04-Terminal.md) the centre of an extremizer is at most $`s`$, with no free axis exactly when $`c=s`$.

> **Axis assertion $`P(c)`$.** For any extremizer of centre $`c`$, each free axis $`p`$ belongs to a linear cut $`\ell(x)=1`$ of squared mass $`m`$.

Cuts here are conditions on physical labels. The transform of a cut of squared mass $`m`$ is a half-difference of two $`\pm m`$ values, hence in $`0,\pm m`$. The mass gap in [§2 of the first-inverse proof](06-Inverse.md) makes the cut a signed $`m`$-point flat with affine character signs. Write its support as $`a+K`$, with $`\ell(a)=1,\ell(K)=0`$. Folding along any of its points gives the same row on $`H=\ker\ell`$, as the folded-in term is always $`\chi_\rho1_K`$ where $`\rho`$ is the sign slope of the flat. Thus if one of its points is a free axis then all are. Call such a cut a **free cut**. Mass $`m`$ alone does not imply freeness.

### 2. Constant positive cells and free cuts

**Lemma 1.** An extremizer has no constant positive cell ($`g_B=+m`$) of codimension $`k<h`$. If $`Z`$ is a constant positive cell of codimension $`h`$ with normal space $`T`$, and $`\ell=1`$ is a free cut supported on $`a+K`$, then

1. $`Z`$ is disjoint from the transform support $`S`$ of the cut.
2. $`\ell(T)=0`$ and $`T\ne K`$.

**Proof.** The extraction from a constant positive cell of codimension $`k`$ is $`x\chi_\rho1_T`$, $`x=m/2^k`$. Remove it and put a homogenised extremizer of magnitude $`x`$ on fresh private coordinates over the same cell, tensoring physically with $`\chi_\rho1_T`$. This row has a private label bit, omits the origin and has linear rank $`2x-1`$, as explained in the note below using the [basic construction](01-Foundation.md). Fibre differences of the new branch recover all of $`T`$, so the original rank is retained with an additional $`2x-1`$ dimensions. The centre becomes $`c-x`$. For $`x>1`$ the gain $`2x-1+|c-x|-c\ge x-1>0`$ contradicts the integer rank bound.

On $`S`$ the transform of the cut agrees with $`g_B`$, since its nonzero half-difference is saturated. If $`S`$ meets $`Z`$, the two inverse extractions have strictly positive inner product, so some $`q\in T\cap(a+K)`$ carries agreeing signs. The entire $`Z`$ then lies in the aligned half-space for the free axis $`q`$. This makes it a codimension-$`(h-1)`$ positive cell of the extremal quotient, a contradiction. If $`\ell(T)\ne0`$, then $`Z`$ and $`Z+\ell`$ are disjoint and both positive since the cut transform vanishes on $`Z`$. Their union would again be a codimension-$`(h-1)`$ positive cell. Thus $`\ell(T)=0`$. Finally, if $`T=K`$, fold along $`a`$. Both $`S`$ and $`Z`$ meet the aligned half-space transversely, each giving a positive cell of codimension $`h`$. Indeed $`a\notin K`$ and $`g_B=mB_a\chi(a)`$ on $`S`$. They remain parallel and disjoint. In a binary space their union is an affine cell of codimension $`h-1`$ because one adds a single vector joining the two cosets to their common direction space. This gives the same contradiction. This proves the lemma.

**Ambient compression.** If the support spans a proper subspace, a prescribed positive cell projects to a positive cell in the dual of that subspace. Any drop in codimension from $`h`$ would violate the first part of Lemma 1. Thus the original cell is the full preimage of its projection, and the prescription in Theorem A applies before compression too.

**Moving a cell back.** After folding a free cut, it becomes the extraction $`\chi_\rho1_T`$ of a constant positive cell in the quotient. Reversing this operation moves the centred flat to a fresh label $`q+T`$ with a possible overall sign. By Lemma 1 all free cuts in the quotient survive this move unchanged, extending their linear bits by zero on $`q`$. They remain free. Indeed, folding along $`j`$ in such a cut in the quotient drops rank by one. After the move, folding first along $`j`$ and then along $`q`$ gives the same double quotient. The coefficient at $`q`$ is unchanged by the first fold since the cut through $`j`$ kills $`q`$ and misses $`q+T`$. Thus the first quotient has exactly one more dimension than the double quotient.

**Exchange rule.** Let $`B`$ have centre $`c`$ and fold along a free $`p`$ to $`A`$. Suppose a free cut of $`A`$ still has squared mass $`m`$ on pulling it back to $`B`$. Knowing $`P(c+1)`$ then gives a free cut through $`p`$ in $`B`$. Indeed take the unique occupied lift $`q`$ of a point $`j`$ of the quotient cut. Then $`B_{q+p}=0`$ and after alignment $`B_q=A_j`$. After folding along $`q`$ the coefficient at $`p`$ is still a unit, and folding along $`p`$ next gives the fold of $`A`$ along $`j`$. This double quotient has rank $`r-2`$, so $`q`$ is free and $`p`$ is free in the first quotient. Apply $`P(c+1)`$ there to get a free cut through $`p`$. Since $`p`$ lies on the zero side of the original cut through $`q`$, moving the cell back preserves that cut through $`p`$ in $`B`$. Uniqueness of the occupied lifts follows since the $`m`$ nonzero quotient buckets already exhaust the squared mass $`m`$.

### 3. The general downward induction

Suppose $`c+2<s`$ and both $`P(c+1)`$ and $`P(c+2)`$ are known. Choose a free axis $`p`$ of $`B`$. Modulate so that $`B_p=1`$ and write its positive and negative folds as $`A,C`$, with centres $`c+1,c-1`$. They agree modulo two. Choose a free cut of $`A`$, with plane $`e+T`$ and kernel $`H`$ of its defining linear bit, $`|T|=m`$. Folding $`A`$ along any $`e+t`$, $`t\in T`$, gives the **same** extremal row $`D`$ on $`H`$, of centre $`c+2`$. Fold $`C`$ along the same axis with its own alignment,

```math
 F_t(w)=C(w)+\epsilon_t C(w+e+t),\qquad
 \epsilon_t=\mathrm{sgn}\,C(e+t),\qquad w\in H .
```

The sign is defined since this coefficient is odd. The rows $`F_t`$ and $`D`$ agree modulo two. Combining $`D,F_t`$ by their half-sum and half-difference on $`H`$ and $`H+p`$ gives an integer flat row. Its rank is at least $`\dim H=r-2`$ and its centre is $`c+(1+|C(e+t)|)/2`$. The rank bound allows only two cases.

* For $`|C(e+t)|=3`$ the combined rank is exactly $`\dim H`$. Its linear span projects isomorphically onto $`H`$, so its support is on a linear graph and $`F_t`$ is a character modulation of $`D`$.
* For $`|C(e+t)|=1`$ the combined centre is $`c+1`$ with coefficient one at $`p`$. Its rank is $`\dim H+1`$, so it is extremal and $`p`$ is free. By $`P(c+1)`$ there is a free cut through $`p`$. Folding along $`p`$ gives $`D`$, so $`F_t`$ is obtained by subtracting twice a constant positive cell extraction from $`D`$, then modulating by a character. The modulation accounts for the choice of linear complement.

By $`P(c+2)`$ there is a free cut $`\ell=1`$ of $`D`$ with support $`J=j+K`$. Lemma 1 gives $`\ell(T)=0,\ K\ne T`$. The row $`A`$ moves back a positive cell of $`D`$ with normal space $`T`$, so extending by $`\ell(e)=0`$ preserves this free cut in $`A`$. For every $`t`$, Lemma 1 also makes the restriction of $`F_t`$ to $`\ell=1`$ a character modulation of the cut of $`D`$. On that half-space put $`f(w)=C(w)`$ and $`b(w)=C(w+e)`$. Then

```math
 f(w)+\epsilon_t b(w+t)=0\quad(w\notin J),\qquad
 f(w)+\epsilon_t b(w+t)\in\{-1,1\}\quad(w\in J). \quad(1)
```

The array $`b`$ is even. In each $`T`$-coset in this half-space choose $`w\notin J`$, possible since $`K,T`$ have the same size and are different. Throughout the coset $`b(w+t)=-\epsilon_t f(w)`$. If $`b`$ is nonzero on some coset then at this outside point $`|f(w)|\ge2`$. Substituting $`w+u`$ for any $`u\in T`$ gives

```math
 F_t(w+u)=f(w+u)-\epsilon_t\epsilon_{t+u} f(w).
```

The left side stays in $`[-1,1]`$, so $`\epsilon_t\epsilon_{t+u}`$ is independent of $`t`$ or two values would differ by at least four. Hence $`\epsilon`$ is an affine character and $`b`$ varies with a common slope along all $`T`$-cosets.

But $`b`$, extended by zero off this half-space, has Walsh magnitude at most $`m`$, since it is a translate of two successive physical cuts of $`C`$, each taking half-sums or half-differences in frequency. Removing the common $`T`$ character and quotienting by $`T`$ leaves transform magnitude at most $`m/|T|=1`$. Inversion bounds every quotient coefficient by one in absolute value. All are even, so $`b=0`$. The support of $`C`$ on the extended cut is therefore exactly $`J`$ with unit coefficients, giving the same squared mass as $`A`$. The lifted cut of $`B`$ has squared mass $`m`$, the mean of those of the two branches. Exchange proves $`P(c)`$.

This step needs a free axis in $`D`$. We treat $`c=s-1,s-2`$ separately below, without assuming any free axis at a terminal state.

### 4. Free axes when a complete split is known

Suppose an extremizer has a complete decomposition. Each inverse extraction is a signed $`m`$-point affine flat with unit affine character signs. Write $`T_i`$ for the leaf directions and $`W_N=\sum_i T_i`$. If $`a`$ flats contain zero, then $`a\ge c`$. Normal-space counting gives

```math
 2m-1-c=r\le\dim W_N+m-a\le m-1+m-c .
```

Thus equality holds throughout. The $`c`$ flats containing zero have positive signs at the origin and correspond to constant positive cells. The remaining $`m-c`$ flats have labels linearly independent modulo $`W_N`$. Call them labelled leaves. Choose a complement so that the corresponding leaves are $`e_i+T_i`$ for independent coordinate vectors $`e_i`$. Since the frequency-cell indicators sum to one,

```math
 \sum_{\mathrm{all\ leaves}}\chi_{\rho_i}1_{T_i}=m\delta_0 . \quad(2)
```

If $`0\ne p\in W_N`$ is occupied, $`B_p`$ comes only from leaves through zero. By (2) some labelled leaf has $`p\in T_i`$ and $`\chi_{\rho_i}(p)=-\mathrm{sgn}\,B_p`$. Its independent label bit gives a nonzero witness in $`D_p`$. Thus all free axes lie in labelled leaves, isolated by the independent bits, proving the axis assertion here. The [first-inverse classification](06-Inverse.md) gives complete splitting at centre $`s-1`$, so we have $`P(s-1)`$. For $`m=2`$ there is only the terminal case.

At centre $`s-1`$ there are $`s+1`$ labelled leaves. Their normal spaces span $`W_N`$ since by (2) the remaining centre part is $`m\delta_0`$ minus the corresponding untranslated rows. By the [maximal partition tree](05-Partition.md) the leaves group into terminal pairs or quartets. At any binary or four-way node with one leaf child all children are leaves, since all weighted path lengths are equal.

Each terminal pair has at least one labelled leaf and each terminal quartet at least two, or the labelled normals would fail to span the independent final node space of dimension one or three respectively. These minima sum to $`s`$. Exactly one special group has one extra labelled leaf, either a pair with both labelled or a quartet with three labelled. **Each labelled leaf of the special group is a free cut.** Folding along any of its points leaves the other labelled leaves on independent coordinates with fibre differences still spanning $`W_N`$. In a quartet any two remaining distinct normal planes already span the three-dimensional space. The rank thus drops by exactly one.

Ordinary terminal groups may be written uniformly as two-bit private rows. In an ordinary pair over its parent cell, one side of the selector has constant $`+1`$ and the other has a label character times a sign. This is a two-bit bent row. The two labelled cells of an ordinary quartet are skew lines in three-space. Their normal planes meet in a nonzero direction on which the cells have opposite assignments. Split first along this direction. On each half the labelled leaf uses a new equation and the remaining region is constant $`+1`$. The two new directions are independent modulo the common one, so we may rewrite the ordinary quartet as two ordinary pairs. The transform is unchanged.

### 5. Common budget for the last base case

To prove $`P(s-2)`$ it suffices to consider $`s\ge4`$. Suppose $`B`$ has centre $`s-2`$ and $`p`$ is free. Its two aligned branches $`A,C`$ have centres $`s-1,s-3`$. By the [first-inverse classification](06-Inverse.md), $`A`$ is unit or zero off the centre and has the decomposition of §4. For $`x\ne0`$ write

```math
 e_x=(C_x^2-A_x^2)/4\ge0,\qquad \sum_{x\ne0}e_x=s-2 . \quad(3)
```

Call a quotient cut affected if the sum of $`e`$ on it is positive. By exchange in §2 a single unaffected cut that is free in $`A`$ suffices to give the result through $`p`$. We argue by contradiction assuming that all indicated free cuts of the special group are affected.

The budget below only requires two affected cuts $`X,Y`$ supported on disjoint sets of $`m`$ unit entries each in $`A`$. Freeness is unnecessary here, so it applies to the ordinary components of §6 as well. Each costs at least $`s/2`$, since its lift to $`B`$ has squared mass $`m`$ plus twice the cost and transform in $`0,\pm m`$, so an affected lift has mass at least $`3m/2`$. The budget is less than $`s`$, making the intersection cost positive. Its transform is a multiple of $`s`$, hence its squared mass is at least $`s`$ and its cost at least $`s/2`$. See [§2 of the first inverse](06-Inverse.md). Take their two bits as coordinates and consider the four parts of $`C`$ at frequencies on the common kernel. Write $`H`$ for the physical array on the double hit, $`F_1,F_2`$ for the two exclusive parts, and use hats for transforms on the common kernel. Denote their costs by $`e,e_1,e_2`$. Choose representatives by a direct sum. Then

```math
 \|H\|_2^2=4e,\quad\|F_i\|_2^2=2s+4e_i,\quad
 \widehat H\in\{0,\pm s\}. \quad(4)
```

Indeed four-point inversion makes each term a multiple of $`s`$, and $`H`$ is even with $`\|H\|_1\le2e<2s`$. Write $`\mathcal Z`$ for the support of $`\widehat H`$. On $`\mathcal Z`$ all four coefficients are $`\pm s`$, and on the other addresses only one coefficient is nonzero, of magnitude $`2s`$. Thus $`e_i\ge e-s/2`$. By (3), $`3e-s\le s-2`$, so $`e<3s/4`$. The integer row $`H/2`$ has squared mass $`e`$ and transform in $`0,\pm s/2`$. The small-mass gap gives

```math
 e=s/2,\qquad |\mathcal Z|/|\text{common kernel}|=2/s. \quad(5)
```

Here $`H/2`$ is a signed affine flat of $`s/2`$ points and $`\mathcal Z`$ the associated affine cell.

**Peak test for an exclusive part.** Whenever $`e_i<s/4`$, the transform of $`F_i`$ vanishes outside $`\mathcal Z`$ and $`e_i=0`$. If there were an outside peak of magnitude $`2s`$, modulate the original $`m`$-point plane of odd positions by the character and sign of this peak to get the unit row $`P`$. Outside the plane the coefficients are even, with absolute mass at most $`2e_i`$. Thus

```math
 \langle F_i,P\rangle\ge 2s-2e_i,\qquad
 \|(F_i-P)/2\|_2^2\le 2e_i\lt s/2 .
```

The integer row $`(F_i-P)/2`$ has transform a multiple of $`s/2`$, so it must vanish. This contradicts $`|\widehat F_i|=s`$ on $`\mathcal Z`$. Without outside peaks, (5) and Parseval give $`e_i=0`$. This test also applies below when all three label bits are fixed. It uses magnitude $`s`$ on $`\mathcal Z`$, values $`0,\pm2s`$ off it and density $`2/s`$ for $`\mathcal Z`$.

### 6. The special binary group cannot be entirely affected

Let $`x,y`$ be the private bits of the two special labelled leaves. Write $`b`$ for the bit on which their assignments on $`T`$ conflict, the dual coordinate of the final binary node annihilating all other nodes and labels. On the two leaves the three bits $`(x,y,b)`$ take values

```math
 100,\ 101,\ 010,\ 011 ,
```

each carrying $`s`$ unit entries over the common parent normal space $`T_0`$, $`|T_0|=s`$. The other leaves have label $`000`$. Both signs have the same character along $`T_0`$. The six cuts

```math
 (x,y),\qquad (b,b+x+y),\qquad (b+x,b+y)
```

are in three pairs, each pair cutting the two leaves into complementary sections in $`A`$. Each section is a signed $`m`$-point flat, with every point a free axis. Thus all six are free. Suppose all are affected.

The three double hits take $`\{110,111\},\{001,111\},\{001,110\}`$ respectively. By (5) each of these three nonzero even sectors, meaning nonzero patterns with $`x+y=0`$, has cost $`s/4`$. The total $`3s/4`$ already exceeds $`s-2`$ when $`s=4`$, a contradiction. For $`s\ge8`$ the remaining cost is at most $`s/4-2<s/4`$. Thus the peak test applies to each exclusive part of every pair, leaving zero cost. In particular all four odd sectors have only unit entries on $`T_0`$ and all six cuts cost $`s/2`$.

Rewrite the ordinary groups as $`s-1`$ independent two-bit components by §4. Write $`W_0`$ for the physical space of the remaining ancestor coordinates, including $`T_0`$. Each of the three pure labels of an ordinary component has an $`s`$-site unit fibre on its parent normal space. Fix frequencies of $`W_0`$ and all ordinary components. Write $`H_1,H_2,H_3`$ for the transforms of the three nonzero even sectors. Their magnitudes are at most $`2(s/4)=s/2`$ and each pair has sum and difference in $`0,\pm s`$ by inversion of the corresponding double hit. Thus all three are nonzero on the same region with magnitude $`s/2`$. Its density is $`4/s`$ by Parseval.

Consider the first pair $`x,y`$. On this region exactly one of the sum and difference of the two even terms in the double hit has magnitude $`s`$, the other being zero. Both exclusive parts have magnitude $`s`$ at the former $`b`$ frequency and vanish at the latter. Outside the region they vanish. Inversion in $`b`$ gives magnitude $`s/2`$ on precisely this region for the four odd-sector transforms. They depend only on $`W_0`$ frequencies, so the region comes from a set of density $`4/s`$ in $`W_0^*`$.

If a private cut of an ordinary component is affected, it has disjoint support in $`A`$ from each of the six special cuts. Its intersection with each must cost $`s/2`$, forcing it to hit every positive-cost bucket in the three even sectors. Thus in any ordinary component the positive-cost buckets can use only one nonzero private value, since the three nonzero forms cannot all hit one point. Choose another nonzero label there, or any nonzero label if the component is unaffected. This pure term is unaffected and its component coordinate occurs in no other nonzero term.

The chosen pure terms have pairwise disjoint transform supports in $`W_0^*`$ and avoid the region of the odd sectors. Indeed choose in each ordinary component a bit killing its possible affected value and hitting the chosen pure label. Without contamination only the latter condition is needed. Its one-side has exactly two pure terms, with coefficients depending only on the $`W_0`$ frequency. Their sums with the two such terms of a different component each have a unique source. The same holds for sums with any pure odd-sector label, since the odd sectors have only their special private labels. The constant Walsh square forces each corresponding product to vanish. Every chosen pure term has $`s`$ physical unit entries, so its activity density is at least $`1/s`$ by Cauchy and Parseval. The combined density is at least

```math
 (s-1)/s+4/s>1 ,
```

a contradiction.

### 7. The special quartet cannot be entirely affected

The three labelled leaves of the special quartet are isolated by three independent bits $`x_1,x_2,x_3`$. Their normal spaces have the form

```math
 T_i=U\oplus L_i,\qquad |U|=s/2,\qquad L_i\le V,\qquad
 \dim L_i=2,\quad \dim V=3 .
```

Here $`U`$ is the ancestor normal space and the $`L_i`$ are the normal planes of three different frequency lines at this node. The three line directions are independent, since all four directions are distinct and have XOR zero. Any three sum to the remaining nonzero direction. Thus $`T_i\cap T_j`$ has dimension $`h-1`$ and the triple intersection is $`U`$.

Suppose all three cuts are affected. Each pair intersection costs at least $`s/2`$. Among positive-cost buckets the condition $`x_i=1,\ x_j+x_k=1`$ is disjoint from $`x_j=x_k=1`$. If the former were nonempty the double-cut bound would again give at least $`s/2`$, a contradiction. Cycling gives a triple hit for every double hit. Thus the only patterns in $`C`$ on these bits are $`000`$, the three unit labels and $`111`$. Write $`F_1,F_2,F_3,H`$ for the physical arrays of the four nonconstant terms, $`H`$ for the triple hit. Let the costs be $`e_1,e_2,e_3,e`$ and take transforms on the common kernel of all three bits.

The row $`H`$ is even, with $`\|\widehat H\|_\infty\le 2e<2s`$. When $`\widehat H`$ is nonzero the coefficient at $`111`$ of the constant square forces the zero-label term to vanish. The remaining three labels together with $`111`$ form an affine four-set. Their XOR is zero and any three are independent. By four-point inversion after moving one label to zero, all four terms must be $`\pm s`$ with negative product, as a single term would contradict $`0<|\widehat H|<2s`$. When $`\widehat H=0`$ only a constant and three independent single characters remain, so at most one term is nonzero, of magnitude $`2s`$.

The budget and peak test of §5 now apply. In detail, $`e_i\ge e-s/2`$ and $`e<(2/3)s`$, so $`e=s/2`$. The array $`H/2`$ is a signed flat of $`s/2`$ points with direction $`R`$, and its transform support is a cell $`\mathcal Z`$. The three exclusive costs sum to less than $`s/2`$, so at least two are less than $`s/4`$, say the first two. The peak test forces $`e_1=e_2=0`$, so physically they occupy only the original $`T_1,T_2`$ with possibly altered signs. We take the label representatives inside the respective leaf supports.

Each $`\mathrm{supp}\,\widehat F_i`$ for $`i=1,2`$ is precisely $`\mathcal Z`$. Since $`F_i`$ is supported on $`T_i`$, this cell is invariant under translation by $`T_i^\perp`$, giving $`R\subset T_i`$. On $`\mathcal Z`$ the signs of $`\widehat F_i/s`$, after translating to a linear space, are nondegenerate quadratic signs in the two bits corresponding to $`T_i/R`$. Indeed after removing the common character along $`R`$ the four physical entries on $`T_i/R`$ are units. Their four transform values are $`\pm2`$, with negative sign product. A negative product on two bits is equivalent to coefficient one on the mixed quadratic term of the binary exponent.

Write $`T_1/R=\langle a,b\rangle,\ T_2/R=\langle a,d\rangle`$, where $`a,b,d`$ are independent. Regard them as coordinates on $`\mathcal Z`$ after choosing an affine origin. The first two quadratic parts are $`ab,ad`$. Since $`\widehat H/s`$ is an affine character on $`\mathcal Z`$, the negative four-term sign product gives the quadratic part of the exponent of $`\widehat F_3/s`$ there as

```math
 a(b+d).
```

This still has rank two. Therefore the inverse of $`1_{\mathcal Z}\widehat F_3`$ is an integer array taking values $`\pm1`$ on an affine flat of $`m`$ points with direction $`R\oplus\langle a,b+d\rangle`$ and zero elsewhere. After the common character along $`R`$ is removed, its signs on the four-point quotient form a bent function. Only integrality and energy are needed in the subtraction below. Removing linear terms only translates it, $`R`$ provides replication and the four local inverse coefficients have magnitude $`s/(2|R|)=1`$. The rest is an integer row of squared mass $`4e_3<2s`$ with transform $`0,\pm2s`$, so it vanishes.

By congruence, $`F_3`$ now occupies exactly the original $`T_3`$, with $`R\subset T_3`$. Hence $`R=U`$. But the calculation gives $`T_3/R=\langle a,b+d\rangle`$, containing the nonzero vector $`a`$ common to the first two quotient planes. Their triple intersection modulo $`U`$ is zero. This contradiction finishes the quartet.

In both cases some special free cut is unaffected. Exchange proves $`P(s-2)`$. The downward induction of §3 proves all $`P(c)`$. The case $`m=1`$ follows from Parseval. For $`m=2`$ the row is terminal, and at $`m=4`$ the only nonterminal positive centre is $`s-1`$. These need no use of §§5–7.

### 8. Retaining prescribed positive cells simultaneously

Start with an arbitrary family of disjoint constant positive cells of codimension $`h`$ in a positive-centre extremizer. Choose a free axis, obtain a free cut by $`P(c)`$ and fold along it. The cut bit annihilates the normals of every prescribed cell and the cut transform support misses all of them. Using the kernel of the cut bit as quotient representatives, the fold simply makes the cut cell positive. The prescribed cells survive at unchanged codimension and we add the new positive cell to the family. In the reverse direction, given a complete partition containing the enlarged family, change the sign on just the added cell to the appropriate new-bit character times a constant sign. This recovers the original row while retaining the original prescribed family.

It remains to embed the prescribed family in the terminal quotient. By [terminal structure](04-Terminal.md), there are $`s`$ cells $`Z_i\subset W^*`$ with normal spaces of size $`s`$ and $`\dim W=s-1`$. On each $`Z_i`$ the normalised transform depends only on the two private bits in $`V_i^*`$ and has three positive values and one negative value.

Project a prescribed positive cell to $`S\subset W^*`$ and let $`q`$ be the rank of the projection of its normal space onto private coordinates. Then $`S`$ has codimension $`h-q`$. If it meets $`j`$ of the $`Z_i`$, then

```math
 2^{q-1}\le j\le q .
```

The lower bound is density. For the upper bound the private fibre must avoid the negative point in each $`V_i^*`$ touched, so its direction annihilates a nonzero bit in that $`V_i`$. These bits are independent and the fibre direction is fixed. Hence there are only two possibilities.

* $`q=1`$. The projection is one $`Z_i`$ and the private condition chooses an all-positive two-point line. This bit has a fixed value throughout $`Z_i`$, since the opposite line contains the negative point. On the remaining two-point line the original sign is an affine character.
* $`q=2`$. The projection is the union of two parallel cells $`Z_i,Z_j`$, so $`T_i=T_j`$. One bit in each of the two private components is fixed by affine functions on $`S`$. In its own half the chosen line must be all positive, so the value is constant, and it is then constant also on the parallel other half. By the [tree theorem](05-Partition.md) an equal-normal pair can only be two leaf children of a binary node, so the possible pairs share no component.

Any two positive lines in the same component intersect. A single-component prescription therefore excludes any other prescription touching that component. For two prescribed cells on the same pair to be disjoint on $`Z_i`$, their lines in the $`j`$ variable must be complementary. The analogous statement holds on $`Z_j`$. This forces the same slopes in both components, selecting the same positive lines in their own components and complementary values on the opposite sides. There are at most two such cells. If given just one, complement the opposite bit on each half to supply the other, possible because the half indicator is affine on $`S`$. Together they cover precisely the two local positive halves. Each remaining half is a cell of codimension $`h`$ carrying an affine character. Split any untouched component using an arbitrary positive line. This retains all prescriptions simultaneously. Reversing the folds proves Theorem A.

### 9. Classification of ordinary unit spectra

Move any support point of an ordinary unit spectrum to the centre and orient it positively. Maximal affine rank is equivalent to $`r+1=2m-1`$. Theorem A gives complete splitting. Each extraction $`P`$ is orthogonal to its remainder, and pointwise $`P^2-PB\ge0`$ forces it to be a signed subset of the array. Thus the physical planes are disjoint. Applying [§5 of the tree classification](05-Partition.md) proves Theorem B. Each labelled leaf is a physical cut of size $`m`$ and there is at least one when $`h\ge1`$. The number of complete decompositions is $`3^b`$, where $`b`$ counts binary nodes with two leaf children.

For integer rows Theorem A also has a direct construction converse. Take a maximal normal-rank partition as above and designate $`c`$ cells constant positive. Give each of the other $`m-c`$ cells an independent label bit and an arbitrary constant sign. If their normal spaces span the entire normal space, the labelled fibres recover normal rank $`m-1`$ through differences, and the resulting support rank is $`2m-1-c`$, giving equality. Section 4 shows that all integer extremizers arise this way. We make no uniqueness assertion for the marked tree in the integer case.

**Note on the replacement in Lemma 1.** Replicate the frequency values outside the constant positive cell along the new coordinates. On the cell take a sharp example of magnitude $`x=2^{h-k}`$ and affine rank $`2x-2`$. Append a common coordinate $`1`$ to its support. Its linear rank becomes $`2x-1`$ and it avoids zero. Tensor this array with the unit character on the normal space of the cell. The transform has magnitude $`2^k x=m`$ there. Differences inside any new fibre recover every old normal, so all replaced sites remain in the span. Projection to the new coordinates accounts for the additional independent dimensions.
