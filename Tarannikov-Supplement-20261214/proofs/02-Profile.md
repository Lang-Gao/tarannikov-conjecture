# 固定中心和峰值的精确公式 / Sharp centre and peak formulae

[总览 / Overview](../README.md) · [中文](#zh) · [English](#en)

<a id="zh"></a>

## 中文

### 1. 精确公式

设二元有限维空间上的整数阵列 $`A`$ 满足未归一 Walsh 变换 $`g=\widehat A`$ 处处为 $`\pm m`$，其中 $`m=2^h,\ h\ge0`$。记 $`r=\dim\langle\mathrm{supp}\,A\rangle`$ 为**线性秩**，$`c=|A_0|`$，$`b=m-c`$。整体调号使 $`A_0=c`$。置

```math
 F(t)=\sum_{u=1}^t\lceil\log_2 u\rceil,\qquad
 R_h(b)=(h+1)b-F(b).
```

空和为零。对 $`b\ge1`$，取 $`k=\lceil\log_2 b\rceil`$，逐层求和得 $`F(b)=kb-2^k+1`$。

**定理 1。** 上界见[两维折叠证明](03-Upper.md)，达到例见本章第 3 节。给定任意整数 $`0\le c\le m`$，允许任意环境维数，最大线性秩为

```math
 \boxed{\quad r_{\max}=R_h(b)
 =\min_{1\le j\le h+1}\{jb+2^{h+1-j}-1\}.\quad} \quad(1)
```

这里 $`j`$ 取整数。$`b>0`$ 时 $`j=h+1-k`$ 达到最小值，$`b=0`$ 时取 $`h+1`$。这也由相邻两式作差得到。$`b\ge m/2`$ 时 (1) 等于 $`m+b-1`$，$`1\le b\le m/2`$ 时在 $`b`$ 处的增量为 $`h+1-\lceil\log_2 b\rceil`$。例如 $`h=5`$、$`c=30`$ 时 $`r\le11`$，只用原全阶线性界得到 33。

**布尔函数表述。** 若 $`f`$ 取 $`0,1`$，所有归一 Fourier 系数是 $`2^{-D}`$ 的整数倍，$`D\ge1`$，且较小水平集密度为 $`b/2^D`$，其中 $`0\le b\le 2^{D-1}`$，则 Fourier 支撑线性秩最大恰为 $`Db-F(b)`$。取 $`m=2^{D-1}`$，以 $`g=m(1-2f)`$ 或其负号代入即可，零频不改变线性秩。反向也成立。故用 $`D`$ 给分母上界时无需假定它是最小指数。若 $`b>0`$，下述达到例确有分母恰为 $`2^D`$ 的系数。

**峰值表述。** 给定 $`1\le p\le m`$，要求 $`\max_x|A_x|=p`$，则支撑最大**仿射秩**为 $`R_h(m-p)`$。上界平移峰值到零。第 3 节构造达到，因其中心非零。特别 $`p=1`$ 复得 $`2m-2`$。这条推论使用了已有全阶定理。

### 2. 不等余维的法空间预算

若 $`t`$ 个不交仿射胞元有法空间 $`T_i`$，$`d_i=\dim T_i`$，则

```math
 \dim\sum_iT_i\le\sum_i d_i-F(t). \quad(2)
```

保留每个 $`T_i`$ 在 $`U_i=T_i\cap\sum_{j\ne i}T_j`$ 上的方程，两两冲突仍在。放大后仍不交，故有一项 $`\dim U_i\ge\lceil\log_2t\rceil`$。删去它恰损失 $`d_i-\dim U_i`$ 维。递归得 (2)。

若 (2) 取等且 $`t>0`$，每个 $`\dim U_i\le\lceil\log_2t\rceil`$，否则先删该项即严格。每次删去达到上限的一项，余族仍取等。并且所有 $`d_i\ge\lfloor\log_2t\rfloor`$。若有一项过小，沿上述删减到 $`2^{\lfloor\log_2t\rfloor}`$ 项时它还在。届时共享维都至多 $`\lfloor\log_2t\rfloor`$，一项严格小，放大后密度和超过一，矛盾。

### 3. 构造及峰值

$`b=0`$ 取 $`A=m\delta_0`$。否则造有 $`b`$ 叶的满二叉树，叶深为 $`k`$ 或 $`k-1`$。$`b=1`$ 用单叶。$`b>1`$ 从深 $`k-1`$ 的完全树选 $`b-2^{k-1}`$ 叶各分为二。每内部节点用独立的一位，按该位分子支。每叶再附加独立私有方程至余维 $`h+1`$，至少有一条，因为 $`k\le h`$。所得胞元 $`P_i`$ 不交，法空间 $`N_i`$ 的总维数为

```math
 b-1+\sum_i(h+1-\mathrm{depth}_i)=(h+1)b-F(b),
```

用到叶深和 $`F(b)+b-1`$。令

```math
 g=m-2m\sum_i 1_{P_i}.
```

每个被减项反演为 $`N_i`$ 上的单位字符，故 $`A`$ 整，中心 $`m-b`$。凡在选定的私有位上分量为一的 $`N_i`$ 内向量均只在本叶出现，且这些向量张成 $`N_i`$，所以秩达到 (1)。同样，任一满足 (2) 取等的余维 $`h+1`$ 族都有 $`\dim U_i\le k<h+1`$，故每叶都有这种私有方向。

核对峰值。含私有位的系数模至多一。仅含内部节点坐标的系数在 $`b\le m/2`$ 时模至多 $`b\le c`$（零点另计）。若 $`m/2<b\le m`$ 且 $`h\ge1`$，树叶深为 $`h-1,h`$。先把每张浅叶用其一条私有方程扩为深 $`h`$ 的一张选中叶，另一半记为未选中，得到 $`m`$ 个等宽基胞元。此时每个选中叶仍有一条私有方程。含最后私有位的系数模至多一，之前用于二分的坐标归入基坐标。在这些基坐标上，$`g`$ 对最后的私有位取均值恰为 $`m`$ 乘未选中胞元并的指标。因此纯基系数模至多 $`m-b=c`$。$`h=0`$ 直接成立。这给出峰值推论。

### 4. 归一化约定与边界

对符号函数 $`u:G^*\to\{-1,1\}`$，令 $`A_x=m\,\mathbb E_\xi u(\xi)\chi_\xi(x)`$，并要求每个 $`A_x`$ 都为整数。字符正交给出 $`g=mu`$，反向从整数阵列取 $`u=g/m`$。因此 $`p`$ 是乘以 $`m`$ 后的峰值，固定 $`p`$ 给的是仿射秩。$`p=m`$ 时只有一个支撑点。$`h=0`$ 时唯一峰值为一。若 $`p=1`$，Parseval 给出恰有 $`m^2`$ 个支撑点。峰值大于一时不能继续假定有 $`m^2`$ 个支撑点。

若用 $`0,1`$ 指标函数 $`f`$，取 $`u=1-2f`$，必要时整体换号。此处 $`\widehat f(x)=\mathbb E_{\xi\in G^*} f(\xi)\chi_\xi(x)`$ 取平均，第 1 节的 $`g`$ 则用未归一化求和。此时 $`D=h+1`$，格点条件为 $`\widehat f(x)\in (2m)^{-1}\mathbb Z`$，零频给出 $`|A_0|=m-b`$，其余频率的支撑不变。这一版本固定的是较小水平集的密度，控制的是线性秩。精确分母结论限定 $`b>0`$。构造中至少一个私有坐标给出绝对值为一的非零系数，故指标版本分母确达 $`2m`$。

<a id="en"></a>

## English

### 1. Exact formula

Let $`A`$ be an integer array on a finite binary vector space with unnormalized Walsh transform $`g=\widehat A`$ taking only $`\pm m`$, where $`m=2^h`$ and $`h\ge0`$. Use **linear rank** $`r=\dim\langle\mathrm{supp}\,A\rangle`$, $`c=|A_0|`$ and $`b=m-c`$. Orient the sign so that $`A_0=c`$. Put

```math
 F(t)=\sum_{u=1}^t\lceil\log_2 u\rceil,\qquad
 R_h(b)=(h+1)b-F(b).
```

The empty sum is zero. For $`b\ge1`$, set $`k=\lceil\log_2 b\rceil`$. Summing by levels gives $`F(b)=kb-2^k+1`$.

**Theorem 1.** See the [folding proof](03-Upper.md) for the upper bound and §3 below for attainment. For every integer $`0\le c\le m`$ the maximum linear rank over all ambient dimensions is

```math
 \boxed{\quad r_{\max}=R_h(b)
 =\min_{1\le j\le h+1}\{jb+2^{h+1-j}-1\}.\quad} \quad(1)
```

Here $`j`$ ranges over integers. For $`b>0`$ take $`j=h+1-k`$, and for $`b=0`$ take $`h+1`$, as is also seen from consecutive differences. For $`b\ge m/2`$ formula (1) equals $`m+b-1`$. For $`1\le b\le m/2`$ its increment at $`b`$ is $`h+1-\lceil\log_2 b\rceil`$. For example at $`h=5`$ and $`c=30`$, $`r\le11`$, compared with 33 from the original linear bound.

**Boolean formulation.** Let $`f`$ take values $`0,1`$, with all normalized Fourier coefficients in $`2^{-D}\mathbb Z`$, $`D\ge1`$, and smaller level-set density $`b/2^D`$, where $`0\le b\le 2^{D-1}`$. The largest linear rank of its Fourier support is exactly $`Db-F(b)`$. Take $`m=2^{D-1}`$ and $`g=m(1-2f)`$ or its negative. The zero frequency does not affect linear rank. This works in both directions. The denominator bound need not be minimal. For $`b>0`$ the construction below has a coefficient of exact denominator $`2^D`$.

**Peak formulation.** For $`1\le p\le m`$, prescribe $`\max_x|A_x|=p`$. The largest **affine rank** of the support is $`R_h(m-p)`$. Translate a peak to zero for the upper bound. Section 3 attains it with nonzero centre. In particular $`p=1`$ recovers $`2m-2`$. The argument uses the earlier all-orders theorem.

### 2. Normal-space budget for varying codimensions

For $`t`$ disjoint affine cells with normal spaces $`T_i`$ and $`d_i=\dim T_i`$,

```math
 \dim\sum_iT_i\le\sum_i d_i-F(t). \quad(2)
```

Keep just the equations on $`U_i=T_i\cap\sum_{j\ne i}T_j`$. Pairwise conflicts survive. The enlarged cells are disjoint, so some $`\dim U_i\ge\lceil\log_2t\rceil`$. Deleting it costs exactly $`d_i-\dim U_i`$ dimensions. Recurse to obtain (2).

At equality for $`t>0`$, every $`\dim U_i\le\lceil\log_2t\rceil`$, since deleting a larger one first gives strict inequality. Deleting one attaining the bound leaves equality. Also every $`d_i\ge\lfloor\log_2t\rfloor`$. Otherwise one smaller cell codimension would persist until $`2^{\lfloor\log_2t\rfloor}`$ members remain. Their shared dimensions would all be at most $`\lfloor\log_2t\rfloor`$ with one strictly smaller, making the enlarged densities sum to more than one.

### 3. Construction and peak

For $`b=0`$ take $`A=m\delta_0`$. Otherwise build a full binary tree with $`b`$ leaves of depth $`k`$ or $`k-1`$. For $`b=1`$ use one leaf. For $`b>1`$ split $`b-2^{k-1}`$ leaves of a complete tree of depth $`k-1`$ in two. Assign an independent bit to each internal node and branch on that bit. Add independent private equations to each leaf to reach codimension $`h+1`$. At least one is needed since $`k\le h`$. The cells $`P_i`$ are disjoint and their normals $`N_i`$ have total dimension

```math
 b-1+\sum_i(h+1-\mathrm{depth}_i)=(h+1)b-F(b)
```

by the leaf depth sum $`F(b)+b-1`$. Set

```math
 g=m-2m\sum_i 1_{P_i}.
```

Each subtracted term inverts to a unit character on $`N_i`$, so $`A`$ is integral with centre $`m-b`$. Within $`N_i`$, all vectors with a one in a chosen private bit occur only in this leaf and span $`N_i`$. Thus the rank attains (1). Equally, for any equal-codimension $`h+1`$ family attaining (2), $`\dim U_i\le k<h+1`$ ensures such a private direction for each leaf.

For the peak, coefficients using a private bit have magnitude at most one. For $`b\le m/2`$ nonzero vectors on internal node coordinates alone have magnitude at most $`b\le c`$. For $`m/2<b\le m`$ with $`h\ge1`$, leaf depths are $`h-1,h`$. Use one private equation at each shallow leaf to select a depth-$`h`$ half, leaving the other half unselected. This gives $`m`$ equal base cells. Each selected leaf still has one private equation. Coefficients using a final private bit have magnitude at most one. The coordinates used for the preliminary splits are now base coordinates. On the base, averaging $`g`$ in the last private bits gives $`m`$ times the indicator of the union of unselected cells. Pure base coefficients thus have magnitude at most $`m-b=c`$. The $`h=0`$ case is immediate. This proves the peak assertion.

### 4. Normalization and boundary cases

For a sign function $`u:G^*\to\{-1,1\}`$ put $`A_x=m\,\mathbb E_\xi u(\xi)\chi_\xi(x)`$ and require all entries to be integers. Orthogonality gives $`g=mu`$. Conversely take $`u=g/m`$. Thus $`p`$ is the peak after multiplication by $`m`$, and fixing it controls affine rank. At $`p=m`$ only one support point remains. At $`h=0`$ the sole peak is one. For $`p=1`$, Parseval gives precisely $`m^2`$ sites. A larger peak precludes this support size.

For a $`0,1`$ indicator $`f`$ use $`u=1-2f`$, up to a global sign. Here $`\widehat f(x)=\mathbb E_{\xi\in G^*} f(\xi)\chi_\xi(x)`$ is an average, while $`g`$ in §1 uses an unnormalized sum. We have $`D=h+1`$ and the grid condition is $`\widehat f(x)\in(2m)^{-1}\mathbb Z`$. The constant coefficient gives $`|A_0|=m-b`$ and all other frequencies retain the same support. This formulation fixes the smaller level-set density and controls linear rank. The statement about an exact denominator requires $`b>0`$. A private coordinate in the construction gives a nonconstant coefficient of magnitude one and hence an indicator coefficient with denominator $`2m`$.
