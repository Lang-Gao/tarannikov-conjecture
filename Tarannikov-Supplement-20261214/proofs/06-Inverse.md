# 首次逆折 / First inverse fold

[总览 / Overview](../README.md) · [中文](#zh) · [English](#en)

<a id="zh"></a>

## 中文

### 1. 两个可能的结构

写 $`m=2^h=2s`$，$`s\ge2`$。用[等号折叠定理](04-Terminal.md)的终止商 $`A`$，

```math
 G=W\oplus\bigoplus_{i=1}^s V_i,\qquad \dim W=s-1,\quad\dim V_i=2 .
```

中心 $`A_0=s`$。第 $`i`$ 支的三个非零私有标签记 $`u_i,v_i,w_i=u_i+v_i`$。标签 $`a\ne0`$ 的物理纤维为 $`a+T_i`$，其中 $`T_i\le W`$ 具有 $`s`$ 个点，系数为公共字符 $`\chi_{\rho_i}`$ 乘常号，三个常号之积为负。其余系数为零。$`Z_i=\{\xi\in W^*:\xi|_{T_i}=\rho_i\}`$ 构成余维 $`h-1`$ 的分割，法向张成整个 $`W`$。

取任意同幅整数平谱 $`C`$ 满足

```math
 C\equiv A\pmod2,\qquad C_0=s-2.
```

在 $`G+\langle p\rangle`$ 的两层放置 $`B(x)=(A_x+C_x)/2,\ B(x+p)=(A_x-C_x)/2`$。因此 $`B`$ 平坦，$`B(0)=s-1,\ B(p)=1`$。它的支撑线性秩是 $`\dim G+1`$，仍取整数秩界等号。这包括任意完整等号链的第一步逆折。更一般地，在原谱到终止商的总核上作字符投影，只要所得另一支的中心为 $`\pm(s-2)`$，整体调号就可使用此定理。

**定理。** $`B`$ 的非中心系数全为 $`0,\pm1`$，且可完整整拆为 $`m`$ 个余维 $`h`$ 的仿射频率胞元。每一胞元上变换符号都是仿射字符。具体地，$`C`$ 只有以下两型。用 $`\xi\in W^*`$ 固定内频率，再在各私有标签上列出 Walsh 系数，即先对物理 $`W`$ 部分求变换。

* **无混合型。** 存在同法空间 $`T_i`$ 的新分割 $`Z_i'`$。在每个 $`Z_i'`$ 上仅有 $`0,u_i,v_i,w_i`$ 四项，系数各为 $`\pm s`$，四符号积为负，且每项符号在该胞元恒定。恰一个胞元的零标签为 $`-s`$。
* **两支交错型。** 仍有同法空间的新分割。恰有一对 $`i,j`$ 满足交错关系，必有 $`T_i=T_j`$。其余胞元如上且零标签为 $`+s`$。适当命名私有标签后，$`Z_i'`$ 上的四项为
  ```math
  v_i,\ w_i,\ u_j,\ u_i+u_j .
  ```
  $`Z_j'`$ 上交换 $`i,j`$。每个胞元的四项仍各为固定的 $`\pm s`$ 且符号积为负。这两处零标签均消失。

反向，任取满足说明的分割和符号即得同余的正确 $`C`$。在两型中，每个分量都保留一条穿过两条私有标签的带号 $`m`$ 点截面，交错对以外的分量保留全部三条。这里的完整整拆允许整数数组在物理空间累加，不要求物理平面支撑互不相交。

### 2. 截面预算

对 $`x\ne0`$ 记

```math
 e_x=\frac{C_x^2-A_x^2}{4}\in\mathbb Z_{\ge0},\qquad
 \sum_{x\ne0} e_x=s-1. \quad(1)
```

这是同余及 Parseval。若 $`P`$ 为不含零的标签集，$`e(P)`$ 表示其权和。$`B`$ 在这些桶的平方和是 $`\sum_{x\in P} A_x^2+2e(P)`$。称 $`P`$ 有污染当 $`e(P)>0`$。私有切指条件 $`\alpha_i(x_i)=1`$，其中 $`\alpha_i`$ 是 $`V_i`$ 上的非零形式。

每条有污染的私有切至少耗 $`s/2`$。原切在 $`A`$ 中有 $`m`$ 个单位点。切取 $`B`$ 的变换是两个 $`\pm m`$ 值之半差，所以在 $`0,\pm m`$ 中。非零整数数组的变换若在 $`0,\pm b`$ 中，且平方和 $`N<3b/2`$，则 $`N=b`$ 且该数组为一张带号 $`b`$ 点平面。确实，均匀取非零变换位置，全部系数绝对值至多 $`N/b<3/2`$，故为单位或零。平移调号使原点为正，则变换的符号、各支撑点字符乘其系数与常号的一致性可用联合估计。具体说，每个带系数字符与变换符号不合的概率为 $`(1-b/N)/2`$，原点常号也同。对任意支撑点 $`x,y`$，有

```math
 A'_x A'_y A'_{x+y}\ge (N/b)\bigl(1-3(1-b/N)\bigr)=3-2N/b>0,
```

其中 $`A'`$ 为平移调号后的该数组。故支撑为子空间且符号为字符，结论成立。代入 $`N=m+2e(P)`$ 即得污染门槛。

若两个独立切在商 $`A`$ 上无公共支撑，则原交的变换是四个 $`\pm m`$ 值的带号和除以四，为 $`s`$ 的倍数。任何非空原交的平方和 $`N`$ 至少为 $`s`$，因为非零变换峰至少 $`s`$，而整数数组的绝对值和至多 $`N`$。于是有

```math
 e(P\cap Q)>0\quad\Longrightarrow\quad e(P\cap Q)\ge s/2. \quad(2)
```

来自不同分量的两条有污染的切必有正权交集，因为总额严格小于 $`s`$。以上论证也适用于一条私有切与其他分量若干私有切的异或。

### 3. 至多两个分量互相混合

按 $`x`$ 在多少个 $`V_i`$ 非零，称私有标签为零、纯或混合。若至少三个分量有污染，各取一条有污染的切 $`X,Y,Z`$。在有权桶上，$`X\cap(Y\mathbin{\triangle} Z)`$ 不可能非空，因为它与 $`Y\cap Z`$ 不交，二者若非空都至少耗 $`s/2`$。轮换知三组两两交相同。更换任一条切或分量，保持另两者，得所有不同分量有污染切的交都是同一个非空集合。凡混合桶一定在其中，因为它至少命中两条不同分量的有污染切。反之，该集合命中每条有污染切。因此每个受影响的分量只有一种有权的非零私有坐标，所有混合桶的联合私有标签相同，记为 $`\gamma`$，其私有重量至少三。

固定 $`\xi\in W^*`$，写 $`H_a(\xi)=\sum_{t\in W}C_{a+t}\chi_\xi(t)`$。对每个分量选非零纯标签 $`a_i`$，在 $`\gamma`$ 涉及的分量中要求 $`a_i\ne\gamma_i`$。若 $`H_\gamma(\xi)\ne0`$，则 $`H_{a_i}(\xi)=0`$，因为平方恒定的 Walsh 和在 $`\gamma+a_i`$ 处的零系数只能由这一对产生。此处私有重量至少三。其余 $`\xi`$ 处，各分量的纯项只依赖独立变量，不能有两个非恒组同时活跃。

每个选定的 $`H_{a_i}`$ 至少占 $`1/s`$ 的 $`W^*`$。事实上 $`C_{a_i+t}\bmod2`$ 恰是 $`1_{T_i}`$。其平移矩阵在模二下有 $`|W|/s`$ 个独立陪集行，实秩不小于模二秩，而 Walsh 对角化给出实秩恰为 $`|\mathrm{supp}\,H_{a_i}|`$。故 $`s`$ 项互不相交且用尽整个空间，和 $`H_\gamma`$ 非空矛盾。

### 4. 没有混合桶时

现在不需要 (1) 的小预算。无混合桶，则同一 $`\xi`$ 至多有一组纯项非零。对每个分量的一条纯标签用上面的秩下界，得各组恰有密度 $`1/s`$，每组的三条标签均在组内处处非零。四点 Walsh 反演只可能得三个纯项和零标签都为 $`\pm s`$，其符号积负。这里可枚举四个 $`\pm m`$ 值，偶数个负号给单项，奇数个给四项。

每一纯标签的 $`W`$ 物理平方和因此为 $`s`$，而 $`T_i`$ 上已有 $`s`$ 个奇数。所以它只在 $`T_i`$ 上取单位，且某一变换值达到 $`s`$，迫使其符号为字符乘常号。对应活跃胞元即 $`Z_i'`$。三个纯项的符号决定零标签的符号，故在该胞元上恒定。平均零标签给 $`s-2`$，恰有一负。记其指标为 $`j`$，则 $`C`$ 在 $`W`$ 上为

```math
 C|_W=s\delta_0-2\chi_{\rho'_j}1_{T_j}.
```

### 5. 有混合桶时

仅两支 $`i,j`$ 有污染。其他 $`s-2`$ 支所有非零标签都只在 $`T_k`$ 上有单位系数。对固定 $`\xi`$，任一这样的支活跃时，其余私有项必须全消失，因为它与其余部分变量独立。按模二秩下界，混合项只能在密度至多 $`2/s`$ 的地址上活跃。每个非零混合标签至少占 $`s/2`$ 个物理桶。这里使用 $`|\mathrm{supp}\,f||\mathrm{supp}\,\widehat f|\ge|W|`$，由逐项 Cauchy 和 Parseval 即得。每桶至少耗一，故只有一个混合标签，取为 $`\gamma=u_i+u_j`$。

任一有污染的切必须命中它，否则它与另一支的有污染切无正权交。故 $`v_i,w_i,v_j,w_j`$ 都无污染。固定 $`\xi`$。对任意 $`a\in\{v_i,w_i\}`$ 及 $`b\in\{v_j,w_j\}`$，$`H_a`$ 和 $`H_b`$ 不可能同时非零。其和标签 $`a+b`$ 在平方中只有这一对来源。若另一对用到 $`\gamma`$，则余下标签 $`a+b+\gamma`$ 是不同于 $`\gamma`$ 的混合标签，已被排除。由秩计数，包括所有其他支在内，每支的两条横向标签都恰在同一片密度 $`1/s`$ 的区域上活跃。这些区域构成分割。横向标签物理上是支撑 $`T_i`$ 或 $`T_j`$ 的单位函数，变换各值至多 $`s`$，平方平均为 $`s`$。故区域是各自的字符胞元 $`Z_i',Z_j'`$，活跃值恒为固定的 $`\pm s`$。其他支同第 4 节。

在 $`Z_i'`$ 上固定其余字符，把私有和看成 $`V_i`$ 上的行。因两条横向标签非零，四项皆有幅 $`s`$。设 $`\epsilon=\chi(u_j)`$。另两项为

```math
 H_{u_i}+\epsilon H_\gamma,\qquad H_0+\epsilon H_{u_j}.
```

二者对任意 $`\epsilon`$ 均为 $`\pm s`$，其积由两条横向项固定。因此若 $`H_\gamma\ne0`$，则 $`|H_\gamma|=|H_{u_j}|=s,\ H_0=H_{u_i}=0`$。对 $`Z_j'`$ 对称。故混合桶总耗费至多 $`s/2`$，由 (2) 恰为 $`s/2`$。于是两区处处混合活跃，恰 $`s/2`$ 个桶各有 $`|C_x|=2`$。变换幅达到绝对值和，且不确定性取等，物理支撑是带号仿射平面，频率支撑 $`Z_i'\cup Z_j'`$ 是余维 $`h-2`$ 仿射胞元。也可直接对这个混合数组除以二应用第 2 节的低质量论证。

两个互补半区平行，$`T_i=T_j=T`$。$`H_{u_i}`$ 仅在 $`Z_j'`$ 有幅 $`s`$，相同的能量论证给在 $`T`$ 上的带号字符，反向同理。四项的相对符号给 $`H_\gamma`$ 在每个半区的常号。中心平均 $`s-2`$ 强制其他每个胞元的零标签是 $`+s`$。写 $`R=\ker(\rho'_i+\rho'_j)\le T`$，则

```math
 C|_W=s\delta_0-2\chi_{\rho'_i}1_R .
```

混合标签的物理纤维是 $`a+R`$，其中 $`a\in T`$，符号为 $`\chi_{\rho'_i}`$ 乘常号，绝对值二。至此已证明两个模型，直接反演也验证逆向成立。两式中的中心以及全部非中心桶给出 $`B`$ 除原点外均为单位或零。若一条私有切没有污染，其在 $`B`$ 中平方和为 $`m`$，故为带号 $`m`$ 点平面。

### 6. 固定法空间下的分割刚性和整拆

先证两次分割 $`Z_i,Z_i'`$ 实为同一整体平移。用[最大法向秩树定理](05-Partition.md)把第一次分割写成独立坐标的二叉、四叉树。对第二次分割，同一根子树下的根方程值也必须相同。二叉时因为跨子树两叶共法向只有根方向且赋值相反。四叉时跨子树两叶共法向是一条线，不同子树间必须相反；固定一子树，另外三方给出其根法平面上的三个不同非零向量，故根赋值仍固定。

对于四叉根，两套分割在每条共线上的赋值之差是两侧共用的一位。把六个位放在 $`K_4`$ 的边上，每个顶点处三位之和零，因为它们来自同一平面上的线性形式。此空间维三，例如任选一个三角形的三位即可唯一补齐。根的三维平移空间单射到该空间，因而覆盖。二叉根也可平移配准。消去根后各子树独立，归纳得统一平移 $`\tau\in W^*`$。

将 $`C`$ 乘 $`\chi_\tau`$ 即可令 $`Z_i'=Z_i`$。这只是在 $`B`$ 中施加线性变换 $`x+bp\mapsto x+(b+\tau(x_W))p`$。以下已作此配准。对于无混合型的任一支，在对应 $`Z_i`$ 内，$`p`$ 的两个频率分别给同一二维空间上两行四项 bent 和。归一化符号都是同一个非退化二次符号乘仿射字符，因为四个符号之积负。固定其中一个私有频率位，使两行之商不再依赖另一个私有频率位，便得到两个余维 $`h`$ 胞元，每个上符号仿射。确实，应当固定两行符号之商的线性部，若其恒定则任选一位。两支合成时只新增 $`p`$ 的线性项。交错型中其余 $`s-2`$ 支同样处理。

对交错型的两支，用物理空间完成最后四张平面。先各取 $`v_i,w_i`$ 和 $`v_j,w_j`$ 的整条无污染切。剩余先扣除前段其余支在 $`W`$ 中各贡献的 $`\chi_{\rho_k}1_{T_k}`$。由分割恒等式 $`\sum_k\chi_{\rho_k}1_{T_k}=s\delta_0`$，余下四个部分如下，每个大小 $`s`$。

* 零私有标签在 $`R+\langle p\rangle`$ 上，沿 $`p`$ 同号，因为两层均为 $`\chi_{\rho_i}1_R`$。
* 混合标签在 $`u_i+u_j+a+R+\langle p\rangle`$ 上，沿 $`p`$ 异号。
* $`u_i,u_j`$ 两部分投到 $`u_i+T,u_j+T`$，都为单点图。图的斜率是 $`\delta=\rho_i+\rho_j`$，符号从 $`A`$ 继承。

四部分均沿 $`R`$ 按同一字符调号。选 $`d\in T\setminus R`$。除去共同字符并商去 $`R`$，得到四条线。前两线方向 $`p`$，斜率相反。后两线方向 $`d+p`$，符号斜率也相反。四个基点的和属于 $`\langle p,d+p\rangle`$，因为 $`a\in T`$ 且 $`T/R`$ 为一维。可从每线各取一点使和为零。若四符号积负，同时换掉前两线的选择，和仍为零而积为正。余下四点的和也是零且符号积正。所以有两个带号四点平面，恢复 $`R`$ 得两张带号 $`m`$ 点平面。

这样 $`B`$ 是 $`m`$ 张带号 $`m`$ 点平面的和。每张变换的支撑为密度 $`1/m`$ 的胞元。因为总变换无零点，密度和恰一，它们必两两不交且完整覆盖。这证明了整拆。

<a id="en"></a>

## English

### 1. The two possible structures

Write $`m=2^h=2s`$ with $`s\ge2`$. Use the terminal quotient $`A`$ of the [equality-fold theorem](04-Terminal.md),

```math
 G=W\oplus\bigoplus_{i=1}^s V_i,\qquad \dim W=s-1,\quad\dim V_i=2 .
```

Its centre is $`A_0=s`$. Denote the three nonzero private labels of branch $`i`$ by $`u_i,v_i,w_i=u_i+v_i`$. At label $`a\ne0`$ of that branch the physical fibre is $`a+T_i`$, where $`T_i\le W`$ has $`s`$ points. The coefficients are a common character $`\chi_{\rho_i}`$ times constant signs of negative product on the three fibres. Other coefficients vanish. The cells $`Z_i=\{\xi\in W^*:\xi|_{T_i}=\rho_i\}`$ partition in codimension $`h-1`$, with normals spanning $`W`$.

Take any integer flat row $`C`$ of the same magnitude with

```math
 C\equiv A\pmod2,\qquad C_0=s-2.
```

Put $`B(x)=(A_x+C_x)/2,\ B(x+p)=(A_x-C_x)/2`$ on the two layers of $`G+\langle p\rangle`$. Then $`B`$ is flat with $`B(0)=s-1,\ B(p)=1`$. Its linear support rank is $`\dim G+1`$, still attaining the integer rank bound. This includes the first inverse step in every complete equality chain. More generally, for a projection by any character of the full kernel to the terminal quotient, an overall sign on that branch suffices whenever the new central coefficient is $`\pm(s-2)`$.

**Theorem.** Every off-centre coefficient of $`B`$ lies in $`0,\pm1`$, and $`B`$ splits completely into $`m`$ codimension-$`h`$ affine frequency cells with affine character signs on each. Specifically, $`C`$ has one of two forms. Fix $`\xi\in W^*`$, then list the Walsh coefficients in private labels, obtained by first transforming the physical $`W`$ coordinates.

* **Unmixed.** There is a new partition $`Z_i'`$ with the same normal spaces $`T_i`$. On $`Z_i'`$ the only terms are $`0,u_i,v_i,w_i`$, each with a fixed coefficient $`\pm s`$ and with negative product of signs. Exactly one cell has zero-label value $`-s`$.
* **Two crossing branches.** Again the partition uses the same normals. There is one crossing pair $`i,j`$, necessarily with $`T_i=T_j`$. Other cells are as above, with zero-label value $`+s`$. After naming the private labels suitably, the four terms on $`Z_i'`$ are
  ```math
  v_i,\ w_i,\ u_j,\ u_i+u_j .
  ```
  Exchange $`i,j`$ on $`Z_j'`$. Each cell again has four fixed coefficients $`\pm s`$ of negative sign product. There is no zero label on these two cells.

Conversely, any indicated partition and signs give a valid congruent $`C`$. In both types every branch retains a signed $`m`$-point cut through two private labels. Outside the crossing pair all three cuts survive. Complete integral splitting here permits physical addition of overlapping flat arrays.

### 2. Cut budget

For $`x\ne0`$ set

```math
 e_x=\frac{C_x^2-A_x^2}{4}\in\mathbb Z_{\ge0},\qquad
 \sum_{x\ne0} e_x=s-1. \quad(1)
```

These follow from congruence and Parseval. For a set $`P`$ of labels excluding zero, write $`e(P)`$ for its weight. The squared mass of $`B`$ on these buckets is $`\sum_{x\in P} A_x^2+2e(P)`$. Call $`P`$ affected when $`e(P)>0`$. A private cut has the form $`\alpha_i(x_i)=1`$ for a nonzero linear form on $`V_i`$.

Each affected private cut costs at least $`s/2`$. Its section in $`A`$ has $`m`$ unit sites. The transform of the corresponding cut of $`B`$ is half a difference of two $`\pm m`$ values and lies in $`0,\pm m`$. For a nonzero integer array with transform in $`0,\pm b`$ and squared mass $`N<3b/2`$, we have $`N=b`$ and the array is one signed $`b`$-flat. Indeed all coefficients have magnitude at most $`N/b<3/2`$, by inversion averaging on the nonzero transform support, so they are signed units or zero. Translate and orient the array $`A'`$ to have a positive origin. On the active frequencies the probability that a character weighted by its nonzero coefficient disagrees with the transform sign is $`(1-b/N)/2`$. This holds also for the constant at the origin. For any two support points $`x,y`$ a union bound gives

```math
 A'_x A'_y A'_{x+y}\ge (N/b)\bigl(1-3(1-b/N)\bigr)=3-2N/b>0 .
```

Thus the support is a subspace with character signs, proving the claim. Applying it to $`N=m+2e(P)`$ gives the threshold.

For two independent cuts with no common support in $`A`$, the transform of their lifted intersection is a signed sum of four $`\pm m`$ values divided by four, hence a multiple of $`s`$. A nonempty intersection has squared mass $`N\ge s`$ because a nonzero peak has magnitude at least $`s`$ and the absolute mass of an integer array is at most $`N`$. Therefore

```math
 e(P\cap Q)>0\quad\Longrightarrow\quad e(P\cap Q)\ge s/2. \quad(2)
```

Two affected cuts from distinct branches have positive-weight intersection since the whole budget is less than $`s`$. The intersection estimate also works with one private cut and the symmetric difference of cuts in other branches.

### 3. At most two branches interact

Call a private label zero, pure or mixed according to how many of the $`V_i`$ it hits. Suppose at least three branches are affected and take an affected cut $`X,Y,Z`$ from each of three such branches. On positive-weight buckets $`X\cap(Y\mathbin{\triangle} Z)`$ must be empty, since it is disjoint from $`Y\cap Z`$ and both would cost at least $`s/2`$ if nonempty. Cycling gives identical pair intersections. Changing the cut or branch while keeping the other two shows that all intersections of affected cuts in distinct branches are the same nonempty set. Each occupied mixed bucket is in this set since it hits two affected cuts in different branches. Conversely this set hits every affected cut. Thus there is only one possible nonzero private coordinate of positive weight per affected branch and a common mixed label $`\gamma`$ of private weight at least three.

Fix $`\xi\in W^*`$ and write $`H_a(\xi)=\sum_{t\in W}C_{a+t}\chi_\xi(t)`$. Choose a nonzero pure $`a_i`$ in every branch, avoiding $`\gamma_i`$ on the branches hit by $`\gamma`$. When $`H_\gamma(\xi)\ne0`$, we have $`H_{a_i}(\xi)=0`$, as the vanishing square coefficient at $`\gamma+a_i`$ can only arise from this pair. Its private weight is at least three. At other $`\xi`$ the pure groups depend on independent variables and two nonconstant groups cannot both be active.

Every chosen $`H_{a_i}`$ occupies at least $`1/s`$ of $`W^*`$. Indeed $`C_{a_i+t}\bmod2`$ is exactly $`1_{T_i}`$. Its translation matrix modulo two has $`|W|/s`$ independent coset rows. The real rank dominates the binary rank and equals $`|\mathrm{supp}\,H_{a_i}|`$ by Walsh diagonalisation. The $`s`$ disjoint supports therefore exhaust the frequency space, contradicting nonempty support of $`H_\gamma`$.

### 4. No mixed bucket

This case does not need the small budget in (1). With no mixed bucket, at each $`\xi`$ at most one group of pure terms can be nonzero. Applying the rank lower bound to one pure label per branch gives density exactly $`1/s`$ for every group and all three pure labels are nonzero throughout the group. Four-point Walsh inversion then gives $`\pm s`$ on the three pure labels and zero label, with negative sign product. Indeed an even number of minus signs in four $`\pm m`$ values gives a single term, and an odd number gives four terms.

Each pure label thus has physical squared mass $`s`$ on $`W`$, with $`s`$ odd integers already on $`T_i`$. It is unit-valued there and zero elsewhere. A transform value of magnitude $`s`$ forces character signs times a constant. The active cell is $`Z_i'`$. The three fixed signs determine the zero-label sign on the cell. Averaging this coefficient gives $`s-2`$, leaving exactly one negative cell, say $`j`$. Therefore

```math
 C|_W=s\delta_0-2\chi_{\rho'_j}1_{T_j}.
```

### 5. Mixed buckets present

Only two branches $`i,j`$ are affected. In the other $`s-2`$ branches each nonzero label has unit entries only on $`T_k`$. At fixed $`\xi`$, when such a branch is active the remaining private terms all vanish by independence of its variables from the rest. By the binary rank lower bound, mixed terms can only be active on a set of density at most $`2/s`$. Each nonzero mixed label occupies at least $`s/2`$ physical buckets by $`|\mathrm{supp}\,f||\mathrm{supp}\,\widehat f|\ge |W|`$, a consequence of Cauchy and Parseval. Every such bucket costs at least one, so there is only one mixed label, say $`\gamma=u_i+u_j`$.

Every affected cut hits it, or its intersection with an affected cut of the other branch would have weight zero. Thus $`v_i,w_i,v_j,w_j`$ are unaffected. At fixed $`\xi`$, $`v_i`$ and $`v_j`$ cannot both be active, because their sum has a unique source in the square. This applies to all four pairs $`a\in\{v_i,w_i\}`$ and $`b\in\{v_j,w_j\}`$. A competing pair involving $`\gamma`$ would require a second mixed label $`a+b+\gamma\ne\gamma`$, which was excluded. Including the other branches, the rank count gives a common region of density $`1/s`$ for both transverse terms in each branch, with these regions forming a partition. The transverse coefficients are unit functions supported on $`T_i`$ or $`T_j`$. Their transforms are bounded by $`s`$ in magnitude and have mean square $`s`$. Thus the regions are character cells $`Z_i',Z_j'`$ with fixed active values $`\pm s`$. Other branches work as in §4.

On $`Z_i'`$ hold the remaining variables fixed and consider the row on $`V_i`$. Since the two transverse terms are present all four terms have magnitude $`s`$. With $`\epsilon=\chi(u_j)`$ the other two terms are

```math
 H_{u_i}+\epsilon H_\gamma,\qquad H_0+\epsilon H_{u_j}.
```

Both are $`\pm s`$ for either choice of $`\epsilon`$ and their product is fixed by the transverse terms. Hence when $`H_\gamma\ne0`$ we have $`|H_\gamma|=|H_{u_j}|=s,\ H_0=H_{u_i}=0`$. The argument on $`Z_j'`$ is symmetric. Thus the total mixed cost is at most $`s/2`$ and equals $`s/2`$ by (2). The mixed term is active on both entire regions and exactly $`s/2`$ buckets have $`|C_x|=2`$. The transform reaches the absolute mass and uncertainty is sharp. The physical support is a signed affine flat and the frequency support $`Z_i'\cup Z_j'`$ is a codimension-$`(h-2)`$ affine cell. Equivalently, divide the mixed array by two and apply the small-mass argument of §2.

The two complementary halves are parallel, so $`T_i=T_j=T`$. The term $`H_{u_i}`$ has magnitude $`s`$ only on $`Z_j'`$, giving a signed character on $`T`$ by the same energy calculation, and conversely for $`u_j`$. The four-term sign relation gives a constant sign for $`H_\gamma`$ on each half. Mean $`s-2`$ at the centre forces zero-label value $`+s`$ on all other cells. Writing $`R=\ker(\rho'_i+\rho'_j)\le T`$, we obtain

```math
 C|_W=s\delta_0-2\chi_{\rho'_i}1_R.
```

The mixed fibre is $`a+R`$ with $`a\in T`$, signs given by $`\chi_{\rho'_i}`$ times a constant and magnitude two. This proves the two models. Direct inversion also verifies the converse. Both central formulas and the off-centre buckets show that all entries of $`B`$ off the origin are signed units or zero. Each unaffected private cut has squared mass $`m`$ in $`B`$, hence is a signed $`m`$-flat.

### 6. Rigidity with fixed normals and complete splitting

First, $`Z_i`$ and $`Z_i'`$ differ by one common translation. Use the [maximal normal-rank tree theorem](05-Partition.md) to write the first partition as a binary and four-way tree on independent coordinates. In the second partition root equations are also constant within each child subtree. At a binary root any two leaves from different subtrees share only the root direction and must differ there. At a four-way root any two leaves from different subtrees share one line with opposite assignments. For any fixed child the other three children supply the three distinct nonzero vectors of its root normal plane, so its root assignment is fixed.

For a four-way root the difference between the two assignments on each common line is one bit shared by its two ends. Put these six bits on the edges of $`K_4`$. At each vertex the three bits sum to zero, being evaluations of a linear form on a plane. This space has dimension three, since arbitrary bits on one triangle determine the remaining three uniquely. The three-dimensional group of root translations injects into this space, hence covers it. A binary root can also be aligned by translation. Removing the root leaves independent subtrees, and induction gives a single translation $`\tau\in W^*`$.

Multiplying $`C`$ by $`\chi_\tau`$ makes $`Z_i'=Z_i`$. This only applies the linear map $`x+bp\mapsto x+(b+\tau(x_W))p`$ to $`B`$. Assume this alignment below. For any unmixed branch, on the corresponding $`Z_i`$ the two frequencies of $`p`$ give two four-term bent sums on the same two-dimensional space. The normalised signs are a common nondegenerate quadratic sign times affine characters since the four signs have negative product. Fix one private frequency bit so that the ratio of the two rows is independent of the other bit. This gives two codimension-$`h`$ cells with affine signs, by fixing the linear part of the ratio, or any bit for a constant ratio. Combining the two layers only adds a linear term in the frequency of $`p`$. The same handles the $`s-2`$ unaffected branches in the crossing case.

For the two crossing branches we finish in physical space. Take the unaffected cuts through $`v_i,w_i`$ and through $`v_j,w_j`$ as two full signed flats. Subtract also the contributions $`\chi_{\rho_k}1_{T_k}`$ on $`W`$ from the other branches just handled. By the partition identity $`\sum_k\chi_{\rho_k}1_{T_k}=s\delta_0`$ we are left with the following four pieces of size $`s`$.

* The zero private label occupies $`R+\langle p\rangle`$ with equal signs along $`p`$, since both layers equal $`\chi_{\rho_i}1_R`$.
* The mixed label occupies $`u_i+u_j+a+R+\langle p\rangle`$ with opposite signs along $`p`$.
* The pieces over $`u_i+T,u_j+T`$ are one-point graphs, both with slope $`\delta=\rho_i+\rho_j`$ and signs inherited from $`A`$.

All four pieces have a common translation character on $`R`$. Take $`d\in T\setminus R`$. Remove the common character and quotient by $`R`$ to get four lines. The first two have direction $`p`$ with opposite sign slopes. The other two have direction $`d+p`$, again with opposite sign slopes. The four base points sum to a vector of $`\langle p,d+p\rangle`$, since $`a\in T`$ and $`T/R`$ is one-dimensional. We can take one point on each line with zero sum. If their signs have negative product, change the choices on the first two lines. The sum remains zero and the product becomes positive. The other four points also sum to zero with positive sign product. This gives two signed affine planes of four points each. Restoring $`R`$ gives two signed $`m`$-point flats.

Thus $`B`$ is a sum of $`m`$ signed $`m`$-point flats. Each transform has support on a cell of density $`1/m`$. The sum is nowhere zero and their densities sum to one. These cells partition the entire frequency space, proving complete splitting.
