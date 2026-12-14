# 终止等号态 / Terminal equality

[总览 / Overview](../README.md) · [中文](#zh) · [English](#en) · [基础整数界 / Foundation](01-Foundation.md)

<a id="zh"></a>

## 中文

取 $`m=2^h\ge2`$。沿用[基础证明](01-Foundation.md)第 2 至 5 节的记号，压缩到支撑的线性张成，整体调号使初始中心 $`A_0=c_0>0`$。记当前中心为 $`c`$，秩为 $`r`$，假设 $`r+c=2m-1`$。因零点在支撑中，线性秩等于仿射秩。把任一占用点移至中心再使用整数界，得所有系数的绝对值至多 $`c`$。

沿 $`d_p=0`$ 的非中心轴作配准折叠，即限制到 $`\chi_\xi(p)=\mathrm{sgn}\,A_p`$。秩恰降一，中心增加 $`|A_p|`$。整数界强制 $`|A_p|=1`$，新行仍取等。不断进行，直到每个非中心轴都满足 $`d_p\ge1`$。不能停在秩零，因为此时 $`c\le m<2m-1`$。

### 1. 每个分量恰有三个非零标签

在终止态，第 1 章各级预算均取等。各项松弛非负，故任意分量在任一活跃频率上都达到第 1 章第 5 节平方估计的等号。由 $`n_i\ge2`$ 必有

```math
m=2c_\xi,\qquad \tfrac32 n_i(n_i+1)=(n_i+1)^2,\qquad
K_i a_i^2=n_i(n_i+1)/2 .
```

于是 $`n_i=2`$，$`K_i=3`$，$`a_i=1`$。写 $`s=m/2`$，代回方差恒等式得 $`|T_i|=s`$。每个活跃区域 $`Z_i`$ 的密度为 $`1/s`$，而 $`c_\xi=s`$。在并集以外，整体预算取等强制 $`c_\xi=m`$。

### 2. 覆盖全部频率

设有 $`k\le s`$ 个终止分量。平均给出 $`c=m-k`$，故 $`r=m+k-1`$。由于 $`r\le\dim W'+2k`$，有 $`\dim W'\ge m-k-1`$。精化胞元的法向预算又给 $`\dim W'\le m-1-k`$。每个 $`M_i`$ 在本分量上作用忠实且消去 $`T_i`$，故维数至多 $`n_i=2`$。三个互异非零标签又强制维数至少二。因此 $`\dim W=r-2k=m-k-1`$，由 $`W'\subseteq W`$ 得 $`W'=W`$。

在细分前，$`Z_i`$ 是 $`W^*`$ 中两两不交的余维 $`h-1`$ 胞元，法空间共同张成 $`W`$。直接对它们应用删除法，

```math
m-k-1=\dim W\le\sum_{j=1}^k (h-1-\lceil\log_2 j\rceil)\le s-1.
```

于是 $`k=s`$，$`c=s`$，胞元覆盖全部频率。此时 $`c_\xi=s`$ 恒定，反演说明 $`W\setminus\{0\}`$ 上的系数全为零。

### 3. 后续逆折所用的形式

在每个分量 $`C_i`$ 的两个不同纤维取互邻代表 $`u_i,v_i`$。剪切给出第三代表 $`u_i+v_i`$，三个符号之积为负。令 $`V_i=\langle u_i,v_i\rangle`$。两个代表在 $`M_i^*`$ 的像线性独立，且其余分量的形式均消去它们。因此

```math
G=W\oplus\bigoplus_{i=1}^s V_i,\qquad
C_i=\bigcup_{v\in V_i\setminus\{0\}} (v+T_i),\qquad
\dim W=s-1 .
```

纤维内的符号沿 $`T_i`$ 同按一个字符变化。将变换限制到 $`Z_i`$，在其余频率置零再反演，恰保留 $`C_i`$，并从 $`s\delta_0`$ 得到 $`T_i`$ 上的相应字符。每块有 $`2m`$ 个单位点。由此任一完整自由折叠链恰有 $`s-c_0`$ 步。特别地，正中心等号态在且仅在中心为 $`s`$ 时没有自由轴。

<a id="en"></a>

## English

Take $`m=2^h\ge2`$. Use the notation of §§2–5 of the [foundation](01-Foundation.md), compress to the linear span of the support and orient the sign so that initially $`A_0=c_0>0`$. Write $`c`$ for the current centre and $`r`$ for the rank, with $`r+c=2m-1`$. Since zero is in the support, linear and affine rank agree. Translating any occupied point to the centre and applying the integer bound shows that every coefficient has magnitude at most $`c`$.

An aligned fold along a noncentral axis with $`d_p=0`$ restricts to $`\chi_\xi(p)=\mathrm{sgn}\,A_p`$. It drops rank by one and increases the centre by $`|A_p|`$. The integer bound forces $`|A_p|=1`$ and preserves equality. Iterate until every noncentral axis has $`d_p\ge1`$. Rank zero is impossible since then $`c\le m<2m-1`$.

### 1. Three nonzero labels in every component

At termination all budgets in Chapter 1 are tight. Each slack is nonnegative, so the square estimate of Chapter 1, §5 is sharp for each component at every active frequency. Since $`n_i\ge2`$ we have

```math
m=2c_\xi,\qquad \tfrac32 n_i(n_i+1)=(n_i+1)^2,\qquad
K_i a_i^2=n_i(n_i+1)/2 .
```

Thus $`n_i=2`$, $`K_i=3`$, $`a_i=1`$. Put $`s=m/2`$. The variance identity gives $`|T_i|=s`$. Each active region $`Z_i`$ has density $`1/s`$ and $`c_\xi=s`$ there. Outside their union equality in the global budget forces $`c_\xi=m`$.

### 2. Coverage of the frequency space

Let $`k\le s`$ be the number of terminal components. Averaging gives $`c=m-k`$, hence $`r=m+k-1`$. Since $`r\le\dim W'+2k`$, we have $`\dim W'\ge m-k-1`$. The normal-space budget after refinement gives $`\dim W'\le m-1-k`$. Each $`M_i`$ is faithful on its component and annihilates $`T_i`$, so its dimension is at most $`n_i=2`$. Three distinct nonzero labels force dimension at least two. Therefore $`\dim W=r-2k=m-k-1`$, and $`W'\subseteq W`$ gives equality.

Before refinement the $`Z_i`$ are disjoint cells of codimension $`h-1`$ in $`W^*`$ whose normal spaces span $`W`$. Applying deletion directly yields

```math
m-k-1=\dim W\le\sum_{j=1}^k (h-1-\lceil\log_2 j\rceil)\le s-1.
```

It follows that $`k=s`$, $`c=s`$ and the cells cover. Now $`c_\xi=s`$ everywhere, so inversion eliminates all coefficients on $`W\setminus\{0\}`$.

### 3. Form used for inverse folds

For each component $`C_i`$ take adjacent representatives $`u_i,v_i`$ of distinct fibres. A shear gives the third representative $`u_i+v_i`$ and the three signs have negative product. Set $`V_i=\langle u_i,v_i\rangle`$. The first two representatives have independent images in $`M_i^*`$ and the forms from the remaining components vanish on both. Thus

```math
G=W\oplus\bigoplus_{i=1}^s V_i,\qquad
C_i=\bigcup_{v\in V_i\setminus\{0\}} (v+T_i),\qquad
\dim W=s-1 .
```

The signs along $`T_i`$ change according to the same character in all three fibres. Restrict the transform to $`Z_i`$, put zero elsewhere and invert. This keeps $`C_i`$ and contributes the corresponding character on $`T_i`$ from $`s\delta_0`$. Each block has $`2m`$ unit sites. Every full chain of free folds has exactly $`s-c_0`$ steps. In particular a positive-centre equality state has no free axis exactly when its centre is $`s`$.
