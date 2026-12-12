# 平台布尔函数 Walsh 谱支撑的最大仿射秩
# The maximum affine rank of the Walsh support of a plateaued Boolean function

[中文证明](#zh) · [English proof](#en) · [形式命题 / Formal statements](#formal) · [文献 / References](#references) · [README](README.md)

<a id="zh"></a>

## 中文证明

**原问题。** 对布尔函数 $`f\colon\mathbb F_2^n\to\mathbb F_2`$，取未归一化 Walsh 和与支撑

```math
\begin{aligned}
 W_f(x)&=\sum_y(-1)^{f(y)+x\cdot y},\\
 S_f&=\{x:W_f(x)\ne0\}.
\end{aligned}
```

设 $`|S_f|=4^h`$ 且非零系数等模。仿射秩是包含 $`S_f`$ 的最小仿射子空间的维数，即 $`\dim\langle x-y:x,y\in S_f\rangle`$。Tarannikov 在 [1，第 21 页](#references) 和 [2，第 137 页](#references) 猜想，给定正整数 $`h`$，允许 $`n`$ 变化时该秩的最大值是 $`2^{h+1}-2`$。他已在定理 2 中给出从 $`2h`$ 到此上界候选值的全部构造。本文证明相应的普适上界，并给出达到例以使论证自足。结论涵盖满支撑的 bent 情形与 $`h=0`$ 的单点情形。

令 $`m=2^h`$。由 Parseval，非零 Walsh 幅为 $`2^n/m`$。取 $`A_x=mW_f(x)/2^n`$ 即得取值 $`0,\pm1`$ 的数组，其未归一化变换为 $`m(-1)^{f(y)}`$。反过来，将任一这样的恒幅变换除以 $`m`$ 得符号函数，由反演恢复 $`W_f(x)=2^n A_x/m`$，且 $`\sum_x A_x^2=m^2`$。因此两种表述的支撑和秩完全一致。

### 1. 命题与归纳

令 $`G`$ 为有限维二元向量空间，写 $`\chi_\xi(x)=(-1)^{\xi(x)}`$，其中 $`\xi\in G^*`$。整数数组 $`A:G\to\mathbb Z`$ 的未归一化 Walsh 变换为

```math
g(\xi)=\sum_{x\in G} A_x\chi_\xi(x).
```

下文把坐标 $`0`$ 称为中心。记 $`S=\{x\ne0:A_x\ne0\}`$。

**定理 1（整数系数）。** 若 $`m=2^h`$，$`h\in\mathbb Z_{\ge0}`$，且所有 $`g(\xi)\in\{-m,m\}`$，则

```math
\boxed{\quad\dim\langle S\rangle+|A_0|\le 2m-1.\quad} \quad(1)
```

**推论 2（带号单位谱）。** 允许环境维数变化，设 $`M_h`$ 为所有取值 $`0,\pm1`$、Walsh 幅恒为 $`2^h`$ 的数组的支撑最大仿射维数，记 $`L=\lim_{h\to\infty}M_h/2^h`$。则

```math
\boxed{\quad M_h=2^{h+1}-2\quad(h\ge0),\qquad L=2.\quad} \quad(2)
```

的确，平移一个有支撑的点到零只使 Walsh 变换乘字符。此时 $`|A_0|=1`$，而非中心支撑的线性秩就是原仿射秩。定理 1 给出上界。反向从单点开始。设两份幅 $`m`$ 的带号单位谱各自支撑的仿射秩为 $`r`$，平移后分别包含零，放在独立的空间 $`G_0,G_1`$ 内。另取独立向量 $`u,v`$。第一份在 $`G_0`$ 及 $`G_0+u`$ 同号放两次，第二份在 $`v+G_1`$ 及 $`v+G_1+u`$ 异号放两次。依 $`\chi(u)`$ 的正负恰有一支加倍，故幅为 $`2m`$。支撑仿射秩为 $`2r+2`$。归纳即达上界，取极限得 $`L=2`$。

**零阶。** 当 $`h=0`$ 时，Parseval 给 $`\sum_x A_x^2=1`$。整数性迫使支撑只有一点，系数为 $`\pm1`$。该点在零处时 $`r=0`$ 且 $`|A_0|=1`$，否则 $`r=1`$ 且 $`A_0=0`$，其中 $`r=\dim\langle S\rangle`$。两种情形均有 $`r+|A_0|=1`$。

**定理 1 的归纳。** 以下设 $`h\ge1`$。只在 $`G=\langle S\rangle`$ 上工作，因其所有字符均可延拓。整体调号使 $`c=A_0\ge0`$，记 $`b=m-c`$。对 $`r=\dim G`$ 归纳。若 $`r=0`$，则 $`c=m\le2m-1`$。若 $`r>0`$，对每个 $`p\in S`$，写

```math
\epsilon_p=\mathrm{sgn}\,A_p,\qquad \sigma_p=-\epsilon_p .
```

在 $`\chi_\xi(p)=\epsilon_p`$ 上限制 $`g`$。这是 $`G/\langle p\rangle`$ 上一个整数数组的变换，仍取 $`\pm m`$。选定一条线性补空间后，每个陪集对应的系数为 $`A_x+\epsilon_p A_{x+p}`$，中心为 $`c+|A_p|`$。更换陪集代表不改变该系数是否为零。设

```math
\begin{aligned}
 D_p &= \{\eta\in G^*: \eta(p)=0,\ \forall x\in G,\\
     &\qquad \eta(x)=1\ \Longrightarrow\ A_{x+p}=\sigma_p A_x\},\\
 d_p &= \dim D_p .
\end{aligned}\quad(3)
```

这正是商空间中所有非零系数对应标签的零化子拉回到 $`G^*`$，因而是子空间。新秩为 $`r-1-d_p`$。若某个 $`d_p=0`$，归纳给

```math
r-1+c+|A_p|\le2m-1.
```

因为 $`|A_p|\ge1`$，即得 (1)。余下只需处理

```math
\boxed{\quad d_p\ge1\quad\text{对每个 }p\in S.\quad} \quad(4)
```

这一步允许系数不等幅。没有假设一次限制后仍为单位谱。

### 2. 抵消给出的线性变换

对 $`\eta\in D_p`$，线性对合

```math
U_{p,\eta}x=x+\eta(x)p,\qquad
 A_{U_{p,\eta}x}=\sigma_p^{\eta(x)}A_x \quad(5)
```

保持系数绝对值，并使符号只相差一个字符。一般地，若可逆线性变换 $`U`$ 满足 $`A_{Ux}=\chi_\alpha(x)A_x`$，则

```math
D_{Up}=\{\eta\circ U^{-1}:\eta\in D_p\}.
```

这是将 (3) 换元，并用 $`\sigma_{Up}=\chi_\alpha(p)\sigma_p`$。这类变换对复合、取逆封闭。

在 $`S`$ 上连有向边 $`p\to q`$，当且仅当某个 $`\eta\in D_p`$ 满足 $`\eta(q)=1`$。没有自环。(4) 和 $`S`$ 张成 $`G`$ 保证每点有出边。(5) 给图的自同构。如果 $`p\to q`$，取上述 $`\eta`$，则 $`q+p\in S`$ 且 $`\sigma_{q+p}=\sigma_p\sigma_q`$。

* 若也有 $`q\to p`$，取 $`\theta\in D_q`$ 命中 $`p`$。$`U_{p,\eta}U_{q,\theta}`$ 把 $`p`$ 送到 $`q`$，故 $`d_p=d_q`$，且 $`|A_p|=|A_q|`$。
* 若 $`q`$ 不指向 $`p`$，每个 $`\theta\in D_q`$ 消去 $`p`$。由换元式，$`\theta\circ U_{p,\eta}=\theta`$ 属于 $`D_{q+p}`$。于是 $`U_{q+p,\theta}U_{q,\theta}=U_{p,\theta}`$，符号因子为 $`(\sigma_{q+p}\sigma_q)^{\theta(x)}=\sigma_p^{\theta(x)}`$。这说明 $`\theta\in D_p`$。而 $`\eta\notin D_q`$，故 $`D_q\subsetneq D_p`$。

仅沿双向边取连通分量。其中没有指向分量外的边的称为终止分量，记作 $`C_1,\ldots,C_s`$。单向边严格降低 $`d`$，所以有终止分量。双向边的两个端点可由上述自同构互送，故每个分量内自同构作用传递。只要分量有单向出边，**每个**顶点就有单向出边。因此任一非终止顶点 $`p`$ 可沿纯单向边走到某个终止分量，且路径上 $`D`$ 逐次严格缩小。

### 3. 终止分量的纤维

对每个 $`C_i`$ 定义

```math
\begin{aligned}
 \mathcal{M}_i&=\sum_{p\in C_i}D_p\le G^*,\\
 \pi_i&:G\longrightarrow \mathcal{M}_i^*,\quad x\longmapsto[\eta\mapsto\eta(x)],\\
 T_i&=\langle p+p':p,p'\in C_i,\ \pi_i(p)=\pi_i(p')\rangle .
\end{aligned}
```

$`\mathcal{M}_i`$ 消去 $`S\setminus C_i`$，因为没有单向出边。每个 $`C_i`$ 中的点都被同分量某点命中，故其像非零。各 $`\mathcal{M}_i`$ 直和，因为将一个零关系限制到 $`C_i`$ 就只剩第 $`i`$ 项，而 $`S`$ 张成 $`G`$。令

```math
\begin{aligned}
 \mathcal{M}&=\bigoplus_i \mathcal{M}_i,\qquad W=\mathcal{M}^\perp,\\
 W'&=\sum_i T_i\ \le W .
\end{aligned}
```

**断言 A。** 每个非终止顶点都属于某个 $`T_i`$。确实，从该点 $`p`$ 沿纯单向边走到 $`q\in C_i`$，最后一条边的见证也在 $`D_p`$ 内，故 $`p\to q`$。相应的 $`U_{p,\eta}`$ 把 $`q`$ 送到 $`q+p`$。任取 $`C_i`$ 中 $`q`$ 的双向邻点 $`r`$。取 $`D_q`$ 中命中 $`r`$ 的形式。该形式消去 $`p`$，故经 $`U_{p,\eta}`$ 换元仍相同。于是 $`q+p`$ 指向 $`r`$，且 $`r`$ 也指向 $`q+p`$，因为 $`D_r`$ 消去 $`p`$。故 $`q+p\in C_i`$。它与 $`q`$ 的像相同，所以 $`p\in T_i`$。

**断言 B。** $`C_i`$ 的每个非空 $`\pi_i`$ 纤维恰为 $`T_i`$ 的一个陪集。存在一个共同字符 $`\rho_i`$ 定义在 $`T_i`$ 上，使

```math
\begin{aligned}
 |A_x|&=a_i\in\mathbb Z_{\ge1},\\
 A_{x+t}&=\rho_i(t) A_x
 \quad (x\in C_i,\ t\in T_i).
\end{aligned}\quad(6)
```

绝对值相同来自连通性。为证其余结论，取同纤维的 $`p,p'=p+\delta`$，设 $`q`$ 为 $`p`$ 的双向邻点。因 $`D_q`$ 消去 $`\delta`$，见证 $`q\to p`$ 的同一个形式也见证 $`q\to p'`$。又因 $`q,p'`$ 同属双向边连通分量 $`C_i`$，沿双向路径有 $`d_q=d_{p'}`$。单向箭头会使 $`d`$ 严格下降，故必有 $`p'\to q`$。固定 $`p`$ 的相应剪切将 $`q`$ 送到 $`q+p`$，故 $`q+p`$ 仍在 $`C_i`$。$`D_{p'}`$ 内命中 $`q`$ 的形式消去 $`p`$，所以再沿 $`p'`$ 剪切，得到 $`q+\delta\in C_i`$，且

```math
A_{q+\delta}=\sigma_{p'}\sigma_p A_q .
```

这与从 $`p`$ 到 $`p'`$ 的符号比相同。沿连通路径传播，平移 $`\delta`$ 在整个 $`C_i`$ 上保持支撑和同一符号比。合成这些生成平移得到 (6)，平移合成的符号比由任一非零系数决定，故与表达方式无关并构成字符。纤维包含完整陪集，反向包含由 $`T_i`$ 的定义成立。

### 4. 独立方向至少需要多少标签

写

```math
n_i=\dim(\langle C_i\rangle/T_i),\quad K_i=|\pi_i(C_i)|.
```

下文保留 $`n_i`$，不假定它等于 $`\dim \mathcal{M}_i`$。由断言 A，$`G/W'`$ 由各 $`C_i`$ 的像张成，且相应投影的核包含 $`T_i`$。因此有

```math
r\le\dim W'+\sum_i n_i. \quad(7)
```

下证

```math
K_i\ge n_i(n_i+1)/2. \quad(8)
```

在 $`\langle C_i\rangle/T_i`$ 中，记 $`C_i`$ 的像为 $`\Omega`$。由断言 B，有 $`|\Omega|=K_i`$。同一纤维两点具有相同的邻居，因为所有指向其中一个的形式也命中另一个，且分量内所有边双向。因而 $`\Omega`$ 上仍有连通的无向图，边不缩成自环。(5) 在这个商空间诱导保持 $`\Omega`$ 的剪切，轴为 $`\bar p`$，定义形式消去 $`T_i`$。

可从 $`\Omega`$ 选一组有序基 $`v_1,\ldots,v_{n_i}`$，使每个前缀的图都连通。若已有前缀尚未张成，取一条从其张成内的顶点到外部顶点的边。外部点指向内部点的见证形式必命中某个已有基向量，故可把此外部点添为下一项。

对第 $`j`$ 项，取前 $`j-1`$ 个基向量为轴的全部上述剪切所生成的群。$`v_j`$ 的轨道 $`O_j`$ 落在
$`v_j+\langle v_1,\ldots,v_{j-1}\rangle`$ 内且包含于 $`\Omega`$。当 $`j>1`$ 时，轨道差的线性张成包含与 $`v_j`$ 相邻的某个先前基向量，因为相应剪切将 $`v_j`$ 加上该向量。这个差空间在群下不变，沿已有基的连通图逐边作剪切，就包含全部先前基向量。因此轨道仿射维数为 $`j-1`$，至少有 $`j`$ 个点。$`j=1`$ 时亦然。各轨道在基旗标的不同层，互不相交，求和即得 (8)。

### 5. 频率胞元和秩预算

固定 $`W`$ 上的字符 $`\xi`$，任选其在 $`G`$ 上的延拓。所有延拓再由 $`\eta=\sum_i\eta_i`$ 参数化，其中 $`\eta_i\in \mathcal{M}_i`$。非终止标签和中心只给常数 $`c_\xi`$，其余每个 $`C_i`$ 只随独立变量 $`\eta_i`$ 变化。由 (6)，第 $`i`$ 项在

```math
Z_i=\{\xi:\ \chi_\xi|_{T_i}=\rho_i\}\subset W^*
```

之外恒为零。在 $`Z_i`$ 上该项恰有 $`K_i`$ 个不同的非零 Fourier 标签，系数均为 $`\pm a_i|T_i|`$。这里“非零”指标签不等于零向量，因此该项的平均为零。不同的 $`Z_i`$ 不相交，否则两个独立非恒实函数相加至少取三个值，与 $`g=\pm m`$ 矛盾。

记 $`\mu_i=|Z_i|/|W^*|=1/|T_i|`$。每个终止分量都有双向边，且其两个端点在 $`\langle C_i\rangle/T_i`$ 中非零而不同，故 $`n_i\ge2`$。在 $`Z_i`$ 上，Parseval 与 (8) 给

```math
m^2-c_\xi^2=K_i a_i^2|T_i|^2
 \ \ge\ \frac{n_i(n_i+1)}{2}|T_i|^2.
```

由 $`n_i\ge2`$ 得 $`3n_i(n_i+1)/2\ge(n_i+1)^2`$，因此

```math
\begin{aligned}
 (2m-c_\xi)^2&=3(m^2-c_\xi^2)+(m-2c_\xi)^2\\
 &\ge (n_i+1)^2 |T_i|^2.
\end{aligned}
```

因 $`|c_\xi|\le m`$，开平方得 $`(n_i+1)|T_i|\le 2m-c_\xi`$。乘以 $`1_{Z_i}`$ 并在整个 $`W^*`$ 上平均，得

```math
n_i+1\le m\mu_i+\mathbb E_\xi[1_{Z_i}(m-c_\xi)]. \quad(9)
```

这里右侧的期望取遍全部 $`W^*`$。$`c_\xi`$ 是 $`g`$ 在固定 $`\xi`$ 下的均值，故 $`m-c_\xi\ge0`$ 且 $`\mathbb E_\xi c_\xi=c`$。不交性给

```math
\sum_i(n_i+1-m\mu_i)\le m-c=b. \quad(10)
```

最后使用如下初等法空间计数，并在此给出证明。余维统一为 $`h`$ 的两两不交仿射胞元，其法空间之和的维数至多 $`2^h-1`$。若当前有 $`t`$ 个，法空间为 $`B_i`$，仅在 $`B_i\cap\sum_{j\ne i}B_j`$ 上保留每个胞元的方程。任意两胞元若原来不交，其指定的字符在共同法向上必有冲突，否则能同时延拓，故放大后仍不交。密度和至多一，因此至少一个保留的方程空间维数为 $`\lceil\log_2t\rceil`$ 或更大。删除该胞元，法空间总维数至多损失 $`h-\lceil\log_2t\rceil`$。非负损失上界的总和满足

```math
\sum_{t=1}^{2^h}(h-\lceil\log_2t\rceil)=\sum_{u=0}^{h-1}2^u=2^h-1.
```

每个 $`Z_i`$ 非空，因为 $`T_i`$ 上的字符可延拓到 $`W`$。上面的方差估计给 $`m^2\ge3|T_i|^2`$，故 $`2^{\dim T_i}=|T_i|<m=2^h`$。因此 $`\mathrm{codim}\,Z_i=\dim T_i\le h-1`$。向公共空间添加独立自由坐标，把每个 $`Z_i`$ 用深度 $`h-\dim T_i`$ 的二叉树细分到余维 $`h`$，每个内部节点使用一个私有新坐标。各新坐标都出现在某个子胞元的法空间中，总维数恰增加 $`\sum_i(m\mu_i-1)`$。因此

```math
\dim W'\le m-1-\sum_i(m\mu_i-1).
```

与 (7)、(10) 合并，

```math
\begin{aligned}
 r&\le m-1+\sum_i(n_i+1-m\mu_i)\\
  &\le m-1+b=2m-c-1.
\end{aligned}
```

这就完成了 (4) 分支，定理 1 及推论 2 均得证。

<a id="en"></a>

## English proof

**The question.** For a Boolean function $`f\colon\mathbb F_2^n\to\mathbb F_2`$ put

```math
\begin{aligned}
 W_f(x)&=\sum_y(-1)^{f(y)+x\cdot y},\\
 S_f&=\{x:W_f(x)\ne0\}.
\end{aligned}
```

Assume that $`|S_f|=4^h`$ and that all nonzero Walsh coefficients have the same magnitude. The affine rank is the dimension of the smallest affine subspace containing $`S_f`$, equivalently $`\dim\langle x-y:x,y\in S_f\rangle`$. Tarannikov conjectured in [1, p. 21](#references) and [2, p. 137](#references) that for each positive integer $`h`$ the maximum over all $`n`$ equals $`2^{h+1}-2`$. His Theorem 2 constructs every rank from $`2h`$ to the proposed maximum. We prove the matching universal upper bound and include an attaining construction for completeness. The statement includes the full-support bent case and the singleton case $`h=0`$.

Set $`m=2^h`$. Parseval gives the magnitude $`2^n/m`$ on $`S_f`$. Thus $`A_x=mW_f(x)/2^n`$ takes values $`0,\pm1`$ and its unnormalised transform is $`m(-1)^{f(y)}`$. Conversely, dividing a constant-magnitude transform of this kind by $`m`$ gives a sign function. Inversion recovers $`W_f(x)=2^n A_x/m`$, and $`\sum_x A_x^2=m^2`$. The two formulations have the same support and rank.

### 1. Statement and induction

Let $`G`$ be a finite-dimensional vector space over $`\mathbb F_2`$. For $`\xi\in G^*`$ write $`\chi_\xi(x)=(-1)^{\xi(x)}`$. The unnormalised Walsh transform of an integer array $`A:G\to\mathbb Z`$ is

```math
g(\xi)=\sum_{x\in G} A_x\chi_\xi(x).
```

Call $`0`$ the centre and put $`S=\{x\ne0:A_x\ne0\}`$.

**Theorem 1 (integer coefficients).** If $`m=2^h`$, $`h\in\mathbb Z_{\ge0}`$, and $`g`$ takes values in $`\{-m,m\}`$, then

```math
\boxed{\quad\dim\langle S\rangle+|A_0|\le 2m-1.\quad} \quad(1)
```

**Corollary 2 (signed unit spectra).** Let $`M_h`$ be the maximum affine dimension of the support of a $`0,\pm1`$ array of constant Walsh magnitude $`2^h`$, allowing the ambient dimension to vary. Write $`L=\lim_{h\to\infty}M_h/2^h`$. Then

```math
\boxed{\quad M_h=2^{h+1}-2\quad(h\ge0),\qquad L=2.\quad} \quad(2)
```

Translate a support point to zero. This multiplies the transform by a character. Now $`|A_0|=1`$ and the linear rank of the noncentral support equals the original affine dimension. Theorem 1 gives the upper bound. For attainment start with one point. Take two signed unit arrays of amplitude $`m`$ and affine dimension $`r`$, each translated to contain zero, in independent spaces $`G_0,G_1`$. Add independent vectors $`u,v`$. Place the first array with equal signs in $`G_0`$ and $`G_0+u`$, and the second with opposite signs in $`v+G_1`$ and $`v+G_1+u`$. According to $`\chi(u)`$ exactly one branch doubles, giving amplitude $`2m`$. The new affine dimension is $`2r+2`$. Iteration attains the upper bound and the limit gives $`L=2`$.

**Order zero.** When $`h=0`$, Parseval gives $`\sum_x A_x^2=1`$. Integrality forces a single support point with coefficient $`\pm1`$. Put $`r=\dim\langle S\rangle`$. If the point is zero then $`r=0`$ and $`|A_0|=1`$. Otherwise $`r=1`$ and $`A_0=0`$. In both cases $`r+|A_0|=1`$.

**Induction for Theorem 1.** Assume $`h\ge1`$. Work in $`G=\langle S\rangle`$ since all its characters extend. Reverse the global sign if necessary so that $`c=A_0\ge0`$, and write $`b=m-c`$. Induct on $`r=\dim G`$. For $`r=0`$ we have $`c=m\le 2m-1`$. If $`r>0`$, define for $`p\in S`$

```math
\epsilon_p=\mathrm{sgn}\,A_p,\qquad \sigma_p=-\epsilon_p.
```

Restrict $`g`$ to $`\chi_\xi(p)=\epsilon_p`$. This is the transform of an integer array on $`G/\langle p\rangle`$, still taking values $`\pm m`$. With representatives from a linear complement the coefficient at a coset is $`A_x+\epsilon_p A_{x+p}`$, and the new centre is $`c+|A_p|`$. Vanishing of a coefficient is independent of the representative. Put

```math
\begin{aligned}
 D_p &= \{\eta\in G^*: \eta(p)=0,\ \forall x\in G,\\
     &\qquad \eta(x)=1\ \Longrightarrow\ A_{x+p}=\sigma_p A_x\},\\
 d_p &= \dim D_p .
\end{aligned}\quad(3)
```

This is precisely the pullback of the annihilator of the surviving labels in the quotient, hence is a subspace. The new rank is $`r-1-d_p`$. If some $`d_p=0`$, induction yields

```math
r-1+c+|A_p|\le 2m-1 .
```

Since $`|A_p|\ge1`$, this proves (1). It remains to consider the case

```math
\boxed{\quad d_p\ge1\quad\text{for every }p\in S.\quad} \quad(4)
```

The reduction allows unequal coefficients. It requires no preservation of the unit condition.

### 2. Linear maps arising from cancellations

For $`\eta\in D_p`$ the linear involution

```math
U_{p,\eta}x=x+\eta(x)p,\qquad
 A_{U_{p,\eta}x}=\sigma_p^{\eta(x)} A_x \quad(5)
```

preserves absolute values and twists the signs by a character. More generally, if an invertible linear map $`U`$ satisfies $`A_{Ux}=\chi_\alpha(x)A_x`$, then

```math
D_{Up}=\{\eta\circ U^{-1}:\eta\in D_p\}.
```

This follows by a change of variables in (3), using $`\sigma_{Up}=\chi_\alpha(p)\sigma_p`$. Such maps are closed under composition and inversion.

Draw an arrow $`p\to q`$ on $`S`$ if some $`\eta\in D_p`$ has $`\eta(q)=1`$. There are no loops. Every vertex has an outgoing arrow by (4) and the spanning property of $`S`$. The maps in (5) act by graph automorphisms. For $`p\to q`$, choose a witnessing $`\eta`$. Then $`q+p\in S`$ and $`\sigma_{q+p}=\sigma_p\sigma_q`$.

* If also $`q\to p`$, choose $`\theta\in D_q`$ with $`\theta(p)=1`$. The map $`U_{p,\eta}U_{q,\theta}`$ sends $`p`$ to $`q`$. Thus $`d_p=d_q`$ and $`|A_p|=|A_q|`$.
* Otherwise every $`\theta\in D_q`$ annihilates $`p`$. By covariance, $`\theta\circ U_{p,\eta}=\theta`$ belongs to $`D_{q+p}`$. Therefore $`U_{q+p,\theta}U_{q,\theta}=U_{p,\theta}`$ with sign factor $`(\sigma_{q+p}\sigma_q)^{\theta(x)}=\sigma_p^{\theta(x)}`$. This puts $`\theta`$ in $`D_p`$. Since $`\eta\notin D_q`$, we have $`D_q\subsetneq D_p`$.

Take connected components using mutual edges only. Call those with no outgoing arrow to another component terminal, and denote them by $`C_1,\ldots,C_s`$. One-way arrows strictly decrease $`d`$, so terminal components exist. The two ends of a mutual edge are related by an automorphism as above. Thus automorphisms preserving a given component act transitively on its vertices. If one vertex of the component has a one-way outgoing arrow, **every** vertex does. From any nonterminal $`p`$ we can therefore reach a terminal component using only one-way arrows, with strictly nested $`D`$ spaces.

### 3. Fibres in a terminal component

Define

```math
\begin{aligned}
 \mathcal{M}_i&=\sum_{p\in C_i}D_p\le G^*,\\
 \pi_i&:G\longrightarrow \mathcal{M}_i^*,\quad x\longmapsto[\eta\mapsto\eta(x)],\\
 T_i&=\langle p+p':p,p'\in C_i,\ \pi_i(p)=\pi_i(p')\rangle .
\end{aligned}
```

Each $`\mathcal{M}_i`$ annihilates $`S\setminus C_i`$ by terminality. Every point of $`C_i`$ has a mutual neighbour, so projects to a nonzero label. The $`\mathcal{M}_i`$ are in direct sum, since evaluating a zero relation on $`C_i`$ isolates its $`i`$-th term and $`S`$ spans $`G`$. Put

```math
\begin{aligned}
 \mathcal{M}&=\bigoplus_i \mathcal{M}_i,\qquad W=\mathcal{M}^\perp,\\
 W'&=\sum_i T_i\ \le W .
\end{aligned}
```

**Claim A.** Every nonterminal vertex belongs to some $`T_i`$. Indeed, start at $`p`$ and reach $`q\in C_i`$ along one-way arrows only. The last witness belongs to $`D_p`$, so $`p\to q`$. The corresponding $`U_{p,\eta}`$ sends $`q`$ to $`q+p`$. Choose a mutual neighbour $`r`$ of $`q`$ in $`C_i`$. A form in $`D_q`$ taking value one on $`r`$ annihilates $`p`$ and thus remains the same under the change of variables by $`U_{p,\eta}`$. Hence $`q+p`$ points to $`r`$. The reverse arrow holds too because $`D_r`$ annihilates $`p`$. Consequently $`q+p\in C_i`$. It projects to the same label as $`q`$, proving $`p\in T_i`$.

**Claim B.** Every nonempty $`\pi_i`$-fibre in $`C_i`$ is a whole coset of $`T_i`$. There is a common character $`\rho_i`$ on $`T_i`$ such that

```math
\begin{aligned}
 |A_x|&=a_i\in\mathbb Z_{\ge1},\\
 A_{x+t}&=\rho_i(t) A_x
 \quad (x\in C_i,\ t\in T_i).
\end{aligned}\quad(6)
```

The absolute value is constant by connectivity. Take $`p,p'=p+\delta`$ in one fibre and a mutual neighbour $`q`$ of $`p`$. Since $`D_q`$ annihilates $`\delta`$, the same form that witnesses $`q\to p`$ also witnesses $`q\to p'`$. Both $`q`$ and $`p'`$ lie in $`C_i`$, so a path of mutual edges gives $`d_q=d_{p'}`$. A one-way arrow would strictly decrease $`d`$. Hence $`p'\to q`$ as well. The vertex $`q+p`$ lies in $`C_i`$, being the image of $`q`$ under a shear fixing $`p`$. A form in $`D_{p'}`$ taking value one on $`q`$ annihilates $`p`$. A further shear along $`p'`$ thus gives $`q+\delta\in C_i`$ and

```math
A_{q+\delta}=\sigma_{p'}\sigma_p A_q .
```

This is the same sign ratio as from $`p`$ to $`p'`$. Propagating along connected paths shows that translation by $`\delta`$ preserves the whole component with this sign ratio. Composing the generating translations proves (6). The resulting sign is determined by any one nonzero coefficient, so it is well-defined and multiplicative. Every fibre contains a complete coset, and the reverse inclusion follows from the definition of $`T_i`$.

### 4. Counting labels needed for independent directions

Write

```math
n_i=\dim(\langle C_i\rangle/T_i),\qquad K_i=|\pi_i(C_i)|.
```

We retain $`n_i`$ throughout. No equality with $`\dim \mathcal{M}_i`$ is assumed. By Claim A the images of the $`C_i`$ span $`G/W'`$ and the respective projection kernels contain $`T_i`$. Thus

```math
r\le\dim W'+\sum_i n_i. \quad(7)
```

We prove

```math
K_i\ge n_i(n_i+1)/2. \quad(8)
```

Let $`\Omega`$ be the image of $`C_i`$ in $`\langle C_i\rangle/T_i`$. By Claim B, $`|\Omega|=K_i`$. Points of one fibre have the same neighbours because every incoming witness takes the same value throughout that fibre and all arrows in the component are mutual. We obtain a connected undirected graph on $`\Omega`$, with no edges collapsed to loops. The maps (5) with axes in $`C_i`$ induce shears preserving $`\Omega`$, since their defining forms annihilate $`T_i`$.

Choose an ordered basis $`v_1,\ldots,v_{n_i}`$ from $`\Omega`$ with each prefix connected. To extend a nonspanning prefix, take an edge from a vertex in its span to one outside. A form witnessing the arrow from the outside vertex to the inside one takes value one on some current basis element. The outside vertex can therefore be added while preserving connectivity.

For the $`j`$-th vector, take the group generated by the induced shears with axes among the first $`j-1`$ basis elements. Its orbit $`O_j`$ of $`v_j`$ lies in $`v_j+\langle v_1,\ldots,v_{j-1}\rangle`$ and in $`\Omega`$. When $`j>1`$, the span of orbit differences contains a preceding neighbour of $`v_j`$, because a corresponding shear adds that neighbour to $`v_j`$. This difference space is invariant under the group. Applying shears along the connected graph of preceding basis elements puts all those basis elements into the difference space. Thus the orbit has affine dimension $`j-1`$ and at least $`j`$ points. This holds also for $`j=1`$. The orbits occupy different layers of the basis flag. Summing their sizes proves (8).

### 5. Frequency cells and the rank bound

Fix $`\xi\in W^*`$ and choose any extension to $`G`$. The other extensions are parametrised by adding $`\eta=\sum_i\eta_i`$, with $`\eta_i\in \mathcal{M}_i`$. The centre and nonterminal labels contribute a constant $`c_\xi`$. Each component $`C_i`$ varies only with its own independent variable $`\eta_i`$. By (6) the contribution vanishes outside

```math
Z_i=\{\xi:\chi_\xi|_{T_i}=\rho_i\}\subset W^* .
```

On $`Z_i`$ it has exactly $`K_i`$ distinct nonzero Fourier labels with coefficients $`\pm a_i|T_i|`$. Each label is a nonzero vector, so this contribution has mean zero. The $`Z_i`$ are pairwise disjoint, since two nonconstant real functions of independent variables would have a sum taking at least three values, contradicting $`g=\pm m`$.

Set $`\mu_i=|Z_i|/|W^*|=1/|T_i|`$. Each terminal component contains a mutual edge with distinct nonzero endpoints in $`\langle C_i\rangle/T_i`$, so $`n_i\ge2`$. On $`Z_i`$, Parseval and (8) give

```math
m^2-c_\xi^2=K_i a_i^2|T_i|^2
 \ \ge\ \frac{n_i(n_i+1)}{2}|T_i|^2.
```

Since $`n_i\ge2`$, we have $`3n_i(n_i+1)/2\ge(n_i+1)^2`$, giving

```math
\begin{aligned}
 (2m-c_\xi)^2&=3(m^2-c_\xi^2)+(m-2c_\xi)^2\\
 &\ge (n_i+1)^2 |T_i|^2.
\end{aligned}
```

As $`|c_\xi|\le m`$, taking square roots gives $`(n_i+1)|T_i|\le 2m-c_\xi`$. Multiplication by $`1_{Z_i}`$ and averaging over all of $`W^*`$ yield

```math
n_i+1\le m\mu_i+\mathbb E_\xi[1_{Z_i}(m-c_\xi)]. \quad(9)
```

Here the expectation on the right runs over all $`W^*`$. As $`c_\xi`$ is the conditional mean of $`g`$, we have $`m-c_\xi\ge0`$ and $`\mathbb E_\xi c_\xi=c`$. Disjointness gives

```math
\sum_i(n_i+1-m\mu_i)\le m-c=b. \quad(10)
```

We finish with a dimension bound for normals. The normal spaces of pairwise disjoint affine cells of common codimension $`h`$ span at most $`2^h-1`$ dimensions. Indeed, with $`t`$ cells remaining and normals $`B_i`$, keep for each cell just the equations on $`B_i\cap \sum_{j\ne i}B_j`$. Any two disjoint cells prescribe incompatible values on a shared normal, since consistent prescriptions would extend simultaneously. Thus the enlarged cells remain disjoint. Their densities sum to at most one, so some retained space has dimension at least $`\lceil\log_2t\rceil`$. Removing that cell costs at most $`h-\lceil\log_2t\rceil`$ dimensions in the original sum of normals. These nonnegative bounds sum to

```math
\sum_{t=1}^{2^h}(h-\lceil\log_2t\rceil)=\sum_{u=0}^{h-1}2^u=2^h-1.
```

Each $`Z_i`$ is nonempty because characters of $`T_i`$ extend to $`W`$. The variance bound gives $`m^2\ge3|T_i|^2`$, whence $`2^{\dim T_i}=|T_i|<m=2^h`$. Thus $`\mathrm{codim}\,Z_i=\dim T_i\le h-1`$. Add free coordinates to the common space and subdivide each $`Z_i`$ with a binary tree of depth $`h-\dim T_i`$, using a fresh private coordinate at every internal node. All resulting cells have codimension $`h`$. Every new coordinate occurs among the normals, increasing their total span by exactly $`\sum_i(m\mu_i-1)`$. Therefore

```math
\dim W'\le m-1-\sum_i(m\mu_i-1).
```

Combining this with (7) and (10) gives

```math
\begin{aligned}
 r&\le m-1+\sum_i(n_i+1-m\mu_i)\\
  &\le m-1+b=2m-c-1.
\end{aligned}
```

This completes the case (4), proving Theorem 1 and Corollary 2.

<a id="formal"></a>

## 形式命题 / Formal statements

先看 [AuditStatement.lean](Tarannikov-Lean-20261212/Tarannikov/AuditStatement.lean) 中 `sizedRanks` 的定义，核对量词、归一化和秩的含义。该定义允许环境维数变化，以二元坐标点积定义有理数值的归一化 Fourier 和，以支撑两两差的线性秩定义仿射维数。`IsGreatest` 同时要求上界和达到例。

Start with `sizedRanks` in [AuditStatement.lean](Tarannikov-Lean-20261212/Tarannikov/AuditStatement.lean) to check the quantifiers, normalisation and rank convention. It ranges over ambient dimensions, uses rational normalised Fourier sums with the binary dot product, and measures the linear rank of all pairwise support differences. `IsGreatest` requires both the upper bound and an example attaining it.

| 主题 / Subject | 源文件 / Source | 声明 / Declaration in `Tarannikov` |
|---|---|---|
| 整数界 / Integer bound | [Upper](Tarannikov-Lean-20261212/Tarannikov/Upper.lean) · [AuditStatement](Tarannikov-Lean-20261212/Tarannikov/AuditStatement.lean) | `integer_bound`, `StatementAudit.integerBound` |
| 平移与达到 / Translation and attainment | [Upper](Tarannikov-Lean-20261212/Tarannikov/Upper.lean) · [Join](Tarannikov-Lean-20261212/Tarannikov/Join.lean) | `affine_bound`, `attain` |
| 最大值和极限 / Maximum and limit | [AllOrders](Tarannikov-Lean-20261212/Tarannikov/AllOrders.lean) | `sharp`, `all_orders`, `order_five`, `asymptotic` |
| 布尔函数按支撑大小表述 / Boolean formulation by support size | [AuditStatement](Tarannikov-Lean-20261212/Tarannikov/AuditStatement.lean) | `StatementAudit.support_size_boolean_sharp` |

手证在第 2 节用抵消空间维数作严格下降量，在第 4 节数轨道。Lean 分别用出邻域基数和整层旗标的差空间。单胞元余部的模块未用于全阶定理。复建步骤和核验范围见 [Lean 说明](Tarannikov-Lean-20261212/README.md)。

Section 2 uses the dimension of the cancellation space for strict descent, and Section 4 counts orbits. Lean uses the number of out-neighbours and the difference spaces of entire flag layers, respectively. The all-orders theorem is independent of the single-cell remainder modules. See the [Lean guide](Tarannikov-Lean-20261212/README.md) for reproduction steps and scope.

<a id="references"></a>

## 文献 / References

1. Yuriy Tarannikov. [On affine rank of spectrum support for plateaued function](https://eprint.iacr.org/2005/399). IACR Cryptology ePrint Archive, Report 2005/399. [PostScript](https://eprint.iacr.org/2005/399.ps), p. 3 (仿射秩 / affine rank), p. 19 (定理 / Theorem 2), p. 21 (猜想 / Hypothesis).
2. Yu. V. Tarannikov. [On values of the affine rank of the support of spectrum of a plateaued function](https://www.mathnet.ru/eng/dm65). *Diskretnaya Matematika* **18** (3), 120–137 (2006). 俄文版第 137 页列出猜想 / The conjecture is on p. 137 of the Russian text. [英译 / English translation](https://doi.org/10.1515/156939206778609769), *Discrete Mathematics and Applications* **16** (4), 401–421 (2006).
3. A. V. Khalyavin, M. S. Lobanov and Yu. V. Tarannikov. [On plateaued Boolean functions with the same spectrum support](https://www.mathnet.ru/eng/semr755). *Sib. Elektron. Mat. Izv.* **13**, 1346–1368 (2016), §1.3, p. 1355 (极值问题与稀疏度 / extremality and sparsity).
