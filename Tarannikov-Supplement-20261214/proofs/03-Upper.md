# 分段上界的折叠证明 / Folding proof of the upper envelope

[总览 / Overview](../README.md) · [中文](#zh) · [English](#en)

<a id="zh"></a>

## 中文

**定理。** 采用[主证明](01-Foundation.md)的整数阵列、幅值 $`m=2^h`$、线性秩 $`r`$ 和中心 $`c=|A_0|`$。对每个整数 $`1\le j\le h+1`$，

```math
 r\lt j(m-c)+2^{h+1-j}. \quad(1)
```

取整数上界的最小值得[固定中心公式](02-Profile.md)。这里给一条不调用三类终止分量分类或等号分类的证明。只需要主证明中的折叠、剪切图、纤维与不交胞元计数。关键是斜率至少二时允许一次损失两维。

$`j=1`$ 就是主定理。取 $`j\ge2`$，整体调号使 $`A_0=c`$，压缩至支撑线性张成。对秩归纳。若某个非零支撑轴 $`p`$ 有 $`\dim D_p\le1`$，其中

```math
 D_p=\{\eta:\eta(p)=0,\ \eta(x)=1\Rightarrow A_{x+p}=-\mathrm{sgn}(A_p)A_x\},
```

沿该轴配准折叠，秩损失 $`1+\dim D_p\le2`$，中心增加 $`|A_p|\ge1`$。归纳立即推出 (1)。无非零轴时 $`r=0`$ 亦然。余下每个非零支撑轴都有至少两个独立的抵消形式。

**终止分量中的不邻点。** 记 $`\sigma_p=-\mathrm{sgn}(A_p)`$。按主证明连有向边，沿双向边取连通分量。取无出边分量 $`C`$。在 $`C`$ 内每条边都双向。若 $`p,q`$ 相邻，那么 $`D_p`$ 中消去 $`q`$ 的形式也在 $`D_q`$ 内。事实上，用主证明第 2 节把 $`p`$ 经 $`p+q`$ 送到 $`q`$ 的两次剪切，消去两轴的形式不变。

若 $`p,r,q`$ 为路径而 $`p,q`$ 不邻，$`D_p`$ 中消去 $`r`$ 的形式可经 $`r`$ 传给 $`q`$，因为它还消去 $`q`$。取 $`D_r`$ 中消去 $`p`$ 的非零形式 $`w`$，它属于 $`D_p`$，进而也属于 $`D_q`$。取 $`w`$ 命中的支撑点 $`t`$，必在 $`C`$ 且邻于 $`p,q`$。任意 $`v\in D_p`$，$`v`$ 或 $`v+w`$ 消去 $`t`$，经 $`t`$ 传给 $`q`$。所以 $`D_p=D_q`$。距离二点有同一邻居集，故任两不邻点都有相同的 $`D`$。对任一 $`z\in C`$，若 $`u\in D_z`$ 命中 $`p`$，则 $`p`$ 指向 $`z`$，故 $`q`$ 也指向 $`z`$。若 $`u`$ 消去 $`q`$，便可传给 $`q`$，与 $`q`$ 不指向 $`p`$ 矛盾。因此不邻点在 $`M=\sum_{z\in C}D_z`$ 的全部形式上取值相同。

**一个分量强制一张全负胞元。** 取主证明的纤维平移空间 $`T`$ 与共同平移字符 $`\rho`$。不邻点之和属于 $`T`$，相邻点之和属于 $`C`$，$`C+T=C`$。故

```math
 N=\langle C\rangle=C\sqcup T
```

是子空间。将 $`\sigma`$ 在 $`T`$ 上定义为 $`\rho`$，得到 $`N`$ 上的一个字符。确实，相邻点的乘法来自剪切，同纤维和跨 $`T`$ 的乘法来自共同平移比。$`C`$ 上 $`|A_x|=a\ge1`$ 恒定。取

```math
 Q_C=\{\xi:\chi_\xi|_N=\sigma\}.
```

取 $`M`$ 内命中 $`C`$ 的一个形式 $`u`$。它消去 $`T`$ 和 $`C`$ 外的支撑。在 $`N`$ 中它恰命中一半点，均在 $`C`$。因此每个 $`\xi\in Q_C`$ 满足

```math
 g(\xi+u)-g(\xi)=a|N|>0 .
```

由 $`g=\pm m`$ 得 $`g(\xi)=-m`$，$`a|N|=2m`$，特别 $`\dim N\le h+1`$。两个分量的全负胞元不能相交，否则同时加两条命中形式会把变换值增大 $`4m`$。

**预算。** 这些 $`N`$ 的和张满支撑，因为主证明断言 A 把每个非终止轴送入某个 $`T`$。设有 $`s`$ 张全负胞。每张密度至少 $`1/(2m)`$，负地址总密度 $`(m-c)/(2m)`$，故 $`s\le m-c`$。对余维至多 $`h+1`$ 的不交胞元使用逐个删减法，当前有 $`u`$ 项时可删一项损失至多 $`h+1-\lceil\log_2u\rceil`$ 维。于是

```math
 r\le\sum_{v=0}^{h}\min(s,2^v)
   \le (2^{h+1-j}-1)+js .
```

首项等价于把上述损失按层求和。代入 $`s\le m-c`$ 即为 (1)。

**另得的结构。** 无秩损失至多二的对齐折叠时，每个终止分量直接给出整张全负频胞。全部非中心支撑都在这些胞的法空间之并中。这一结论避开了对只有一个独立抵消形式的分量的分类。它本身不保证每个负地址都在这些胞内。

<a id="en"></a>

## English

**Theorem.** Use the integer array, amplitude $`m=2^h`$, linear rank $`r`$ and centre $`c=|A_0|`$ of the [main proof](01-Foundation.md). For every integer $`1\le j\le h+1`$,

```math
 r\lt j(m-c)+2^{h+1-j}. \quad(1)
```

Minimizing the integer bounds yields the [fixed-centre formula](02-Profile.md). The proof here uses neither the three-type terminal classification nor the classification of equality. It needs the folds, shear graph, fibres and disjoint cell count of the main argument. For slope at least two we can afford to lose two dimensions in one step.

The case $`j=1`$ is the main theorem. Let $`j\ge2`$, orient $`A_0=c`$ and compress to the linear span of the support. Induct on rank. For a nonzero support axis $`p`$ write

```math
 D_p=\{\eta:\eta(p)=0,\ \eta(x)=1\Rightarrow A_{x+p}=-\mathrm{sgn}(A_p)A_x\}.
```

If $`\dim D_p\le1`$, the aligned fold along $`p`$ costs $`1+\dim D_p\le2`$ dimensions and increases the centre by $`|A_p|\ge1`$. Induction gives (1). If the noncentral support is empty, then $`r=0`$ and (1) is immediate. In the remaining case the noncentral support is nonempty and every one of its axes has at least two independent cancellation forms.

**Nonadjacent vertices of a terminal component.** Put $`\sigma_p=-\mathrm{sgn}(A_p)`$. Use the directed edges from the main argument and take connected components of mutual edges. Choose a component $`C`$ with no outgoing edges. Every edge within $`C`$ is mutual. If $`p,q`$ are adjacent, each form of $`D_p`$ vanishing at $`q`$ lies in $`D_q`$. Indeed, both shears sending $`p`$ to $`q`$ via $`p+q`$ in Section 2 of the main argument preserve a form vanishing at both axes.

If $`p,r,q`$ is a path and $`p,q`$ are nonadjacent, each form in $`D_p`$ vanishing at $`r`$ passes through $`r`$ to $`q`$ because it also vanishes at $`q`$. Choose a nonzero $`w\in D_r`$ vanishing at $`p`$. It belongs to $`D_p`$ and hence to $`D_q`$. A support point $`t`$ hit by $`w`$ must be in $`C`$ and adjacent to $`p,q`$. For any $`v\in D_p`$, either $`v`$ or $`v+w`$ vanishes at $`t`$ and passes through $`t`$ to $`q`$. Thus $`D_p=D_q`$. Distance-two vertices have identical neighbours, so any two nonadjacent vertices have identical $`D`$. For any $`z\in C`$, if $`u\in D_z`$ hits $`p`$, then $`p`$ points to $`z`$, and so does $`q`$. If $`u`$ vanished at $`q`$, it could pass to $`q`$, contradicting nonadjacency of $`p,q`$. Nonadjacent vertices therefore agree on all forms in $`M=\sum_{z\in C}D_z`$.

**A negative cell forced by a component.** Take the fibre translation space $`T`$ and common translation character $`\rho`$ of the main argument. Nonadjacent vertices sum into $`T`$, adjacent vertices sum into $`C`$, and $`C+T=C`$. Hence

```math
 N=\langle C\rangle=C\sqcup T
```

is a subspace. Defining $`\sigma`$ on $`T`$ by $`\rho`$ gives a character on $`N`$. Multiplication on adjacent vertices follows from the shears. Within fibres and across $`T`$ it follows from the common translation ratio. Write $`|A_x|=a\ge1`$ on $`C`$. Consider

```math
 Q_C=\{\xi:\chi_\xi|_N=\sigma\}.
```

Choose a form $`u\in M`$ hitting $`C`$. It vanishes on $`T`$ and on the support outside $`C`$. It hits exactly half the points of $`N`$, all in $`C`$. For each $`\xi\in Q_C`$ this gives

```math
 g(\xi+u)-g(\xi)=a|N|>0 .
```

Since $`g=\pm m`$, we get $`g(\xi)=-m`$ and $`a|N|=2m`$. In particular $`\dim N\le h+1`$. The negative cells for distinct components are disjoint. Otherwise adding both hitting forms at a point of intersection would increase the transform by $`4m`$.

**Budget.** The spaces $`N`$ together span the support, because Assertion A in the main argument places every nonterminal axis in some $`T`$. Let there be $`s`$ negative cells. Each has density at least $`1/(2m)`$, whereas the total negative density is $`(m-c)/(2m)`$, so $`s\le m-c`$. Apply the deletion argument to the disjoint cells of codimension at most $`h+1`$. With $`u`$ members remaining one can delete a member losing at most $`h+1-\lceil\log_2u\rceil`$ dimensions. Thus

```math
 r\le\sum_{v=0}^{h}\min(s,2^v)
   \le (2^{h+1-j}-1)+js .
```

The first sum counts the deletion costs by levels. Substitute $`s\le m-c`$ to get (1).

**Additional structure.** When no aligned fold loses at most two ranks, each terminal component directly forces a whole negative cell. All noncentral support points lie in the union of their normal spaces. This avoids classifying components with just one independent cancellation form. The conclusion alone does not ensure that the cells cover every negative address.
