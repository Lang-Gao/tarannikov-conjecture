# 全部极值谱的二元码和点对描述 / Extremizers via binary codes and pair colours

[总览 / Overview](../README.md) · [中文](#zh) · [English](#en) · [Lean](../Tarannikov/PairColour.lean)

<a id="zh"></a>

## 中文

本章的两个充要刻画均已在 Lean 中证明。它们独立于第 7 章的完整分解。这里允许表示重复，最后用带号码的坐标置换判定等价。

### 1. 从谱到码，再从码回到谱

固定 $`h\ge0`$，令 $`m=2^h`$，$`N=m^2`$。若整数谱 $`A`$ 幅值恒为 $`m`$ 且仿射秩为 $`2m-2`$，把任一非零系数移到零点。由[基础整数界](01-Foundation.md)有 $`2m-2+|A_x|\le2m-1`$。故所有占用点都取单位值，Parseval 给出恰好 $`N`$ 个点。

将支撑标为 $`p_i`$，符号为 $`s_i\in\{\pm1\}`$，$`i\in I`$，$`|I|=N`$。取支撑上所有仿射位的取值码

```math
D=\{(c+\ell(p_i))_{i\in I}:c\in\mathbb F_2,\ \ell\in G^*\}.
```

它包含全一字，能分离不同坐标，维数等于仿射秩加一。最后一点由增广列 $`(1,p_i)`$ 的秩得到。全体带号字 $`s_i(-1)^{w_i}`$，$`w\in D`$，其符号和的绝对值为 $`m`$，等价于负号个数只能是 $`(N-m)/2`$ 或 $`(N+m)/2`$。

反之，给出满足上述分离、全一、两种允许重量和 $`\dim D=2m-1`$ 的码与符号。在 $`D^*`$ 中取列 $`p_i(w)=w_i`$，在列上放入 $`s_i`$，其余为零。分离保证列互异，全一保证它们位于一个仿射超平面内。二次对偶同构表明在这些列上读取的仿射位恰为 $`D`$，故仿射秩为 $`2m-2`$，变换绝对值处处为 $`m`$。这给出全部极值谱的一种有限生成法，包含 $`h=0`$。

### 2. 只用点对与线性方程的生成法

任取 $`N`$ 个带号顶点，给每个无序不同点对一种颜色。另把所有对角点对放入单独的零色。每个非零颜色中，正积和负积的点对数必须相等。只需有限多种颜色，可以把无用颜色删去。对每个同色对写方程

```math
w_i+w_j=w_a+w_b\quad\text{若}\quad k(i,j)=k(a,b).
```

若二元解空间能够分离坐标且维数为 $`2m-1`$，按第 1 节取列即得到极值谱。全一字自动是解。事实上对任一解 $`w`$，

```math
\left(\sum_i s_i(-1)^{w_i}\right)^2
=\sum_{i,j}s_i s_j(-1)^{w_i+w_j}=N.
```

每个非零颜色整组抵消，只有对角项留下。Lean 用有序对求和，非对角颜色计数加倍，结果相同。若不同顶点的点对取零色，同色方程将使两个坐标在每个解上都相等，违反分离条件。因此零色只含对角点对。零色的符号积和就是顶点数，Lean 对它要求的 $`4^h`$ 同时确定了顶点数。

**完整性与刚性。** 从任一极值谱开始，以 $`p_i+p_j`$ 为颜色。支撑上的仿射位均满足同色方程。恒幅等式平方后做字符反演，得到每个非零颜色的符号积总和为零。因此解空间 $`E`$ 包含 $`D`$ 且仍满足重量条件。若严格包含，则用 $`E^*`$ 重新取列得到同样幅值、仿射秩更大的谱，与已证上界矛盾。故 $`E=D`$。特别地，只要一个位在支撑上保持每个平行四边形关系，它就是某个仿射函数的限制。此处只用了基础秩界。

### 3. 等价口径

压缩到支撑的仿射张成后，允许仿射同构、整体变号和字符调号。两谱等价当且仅当它们的带号字集合经过一次坐标双射后相等。确实，一个带号字集合中的任意两字逐点相乘给出方向码，集合相等就给出同一仿射取值码。目标空间的每一坐标因此都能由源点的仿射函数表示，反向也成立。两个仿射映射的复合在全部生成点上为恒等，故在仿射张成内互逆。基准符号相差一个仿射位，正好是允许的调号。反向由代入即得。

固定编号的判据是 orbit_iff，加入任意坐标重排的是 unlabelled_iff。此口径忽略无用环境维数，不适用于要求保持指定中心的线性等价。树的结果另见[第 8 章](08-Recovery.md)。

<a id="en"></a>

## English

Both characterizations in this chapter have Lean proofs independent of the complete splitting in Chapter 7. Several inputs may represent the same class. A coordinate permutation test accounts for this freedom.

### 1. Spectra and codes

Fix $`h\ge0`$, put $`m=2^h`$ and $`N=m^2`$. Suppose an integer array $`A`$ has constant Walsh magnitude $`m`$ and affine rank $`2m-2`$. Move any occupied site to zero. The [basic integer bound](01-Foundation.md) gives $`2m-2+|A_x|\le2m-1`$. Every occupied site therefore has unit magnitude, and Parseval gives exactly $`N`$ sites.

Index them by $`p_i`$ with signs $`s_i\in\{\pm1\}`$, $`i\in I`$, $`|I|=N`$. Take the binary code of affine readings on the support

```math
D=\{(c+\ell(p_i))_{i\in I}:c\in\mathbb F_2,\ \ell\in G^*\}.
```

It contains the all-ones word, separates distinct coordinates, and has dimension one greater than the affine rank, by the rank of the augmented columns $`(1,p_i)`$. Every signed word $`s_i(-1)^{w_i}`$, $`w\in D`$, has sum of magnitude $`m`$. Equivalently its number of negative entries is either $`(N-m)/2`$ or $`(N+m)/2`$.

Conversely take signs and a code satisfying these separation, constant-word and weight conditions with $`\dim D=2m-1`$. In $`D^*`$ use the columns $`p_i(w)=w_i`$. Put $`s_i`$ on column $`i`$ and zero elsewhere. Separation makes the columns distinct. The all-ones word places them in one affine hyperplane. By biduality the affine readings on these columns are exactly $`D`$, so the affine rank is $`2m-2`$ and the Walsh magnitude is $`m`$ everywhere. This is a finite generation rule for every order including $`h=0`$.

### 2. A generation rule using pairs and linear equations

Start with $`N`$ signed vertices. Assign a colour to each unordered pair of distinct vertices. Reserve colour zero for the diagonal. In each nonzero colour there must be equally many positive and negative sign products. Unused colours may be deleted. For pairs of the same colour impose

```math
w_i+w_j=w_a+w_b\quad\text{if}\quad k(i,j)=k(a,b).
```

If the binary solution space separates coordinates and has dimension $`2m-1`$, taking its columns as in §1 produces an extremizer. The all-ones word is automatically a solution. Indeed for each solution $`w`$,

```math
\left(\sum_i s_i(-1)^{w_i}\right)^2
=\sum_{i,j}s_i s_j(-1)^{w_i+w_j}=N.
```

Each nonzero colour cancels and only the diagonal remains. Lean counts ordered pairs, doubling both off-diagonal counts. If a distinct pair had colour zero, the equal-colour equations would identify those coordinates in every solution, contradicting separation. Thus only the diagonal has colour zero. Its required sign-product sum $`4^h`$ fixes the number of vertices.

**Completeness and rigidity.** Start with any extremizer and colour by $`p_i+p_j`$. Every affine reading satisfies the equations. Squaring the constant-magnitude identity and applying character inversion gives zero total sign product in each nonzero colour. The solution space $`E`$ contains $`D`$ and still satisfies the weight condition. Strict inclusion would give an array on $`E^*`$ of the same magnitude and larger affine rank, contradicting the established bound. Thus $`E=D`$. In particular every bit on the support respecting all parallelogram relations is the restriction of an affine function. This argument needs only the basic rank bound.

### 3. Equivalence

After compression to the affine hull of the support, allow affine isomorphisms, global sign changes and character modulation. Two spectra are equivalent exactly when a coordinate bijection identifies their sets of signed words. Pointwise products of two signed words recover the direction code in sign notation. Agreement of the sets gives identical affine reading codes. Every target coordinate is therefore an affine function of the source sites, and the converse also holds. The composites of the two affine maps fix every generating site, hence are inverse on the affine hulls. The base signs differ by one affine bit, exactly the allowed modulation. Substitution gives the converse.

The fixed-labelling test is orbit_iff. Arbitrary reindexing is included in unlabelled_iff. This convention disregards unused ambient dimensions and does not impose a distinguished centre. See [Chapter 8](08-Recovery.md) for trees.
