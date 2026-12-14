# 极大法向分割与树 / Partitions of maximal normal rank and trees

[总览 / Overview](../README.md) · [中文](#zh) · [English](#en)

<a id="zh"></a>

## 中文

**定理。** 设 $`s=2^k`$ 个余维 $`k`$ 的仿射胞元分割二元空间，法空间之和秩为 $`s-1`$。压缩到此法空间的对偶后，分割恰由一棵二叉、四叉混合树构造。不同内部节点使用相互独立的坐标空间。二叉节点使用一维坐标和两个并行半区，四叉节点使用三维坐标和一个由四条不同方向仿射线组成的分割。根到每叶的加权深度为 $`k`$，二叉步权一，四叉步权二。无序树恰好分类这些分割的仿射等价类。

非零法向重数的降序列被全二叉树的降序列主序支配。写 $`m=2^h`$。对已完全整拆成 $`m`$ 个余维 $`h`$ 胞元的普通极大秩单位谱，同一无序树恰好分类其仿射等价加整体常号与字符调号的等价类。该谱结论以完全整拆为前提。

### 1. 保秩删减与母分割

令 $`T_i`$ 为胞元法空间。对当前 $`t`$ 个胞元只保留每个胞元在 $`T_i\cap\sum_{j\ne i}T_j`$ 上的方程，放大后仍不交，因为每对的矛盾共法向均保留。于是有一个交空间维数至少 $`\lceil\log_2t\rceil`$。删此项的法向秩损至多 $`k-\lceil\log_2t\rceil`$，全程预算和为 $`s-1`$。因此 $`t>s/2`$ 时可以保秩删，停在 $`t=s/2`$。若此时任一交空间维数是 $`k`$，可先以零损失删它，再走相同预算，严格低于 $`s-1`$，矛盾。故各交空间

```math
U_i=T_i\cap\sum_{j\ne i}T_j
```

至多 $`k-1`$ 维。放大后的不交密度总和为至多一，而每项至少 $`2^{-(k-1)}`$，故每项恰取等，并完整分割。设 $`B=\sum_i U_i`$，取 $`p_i\in T_i\setminus U_i`$。对于每个 $`i`$，$`B\subseteq\sum_{j\ne i}T_j`$，于是 $`p_i`$ 模 $`B`$ 线性独立。母底为 $`B^*`$，母胞元 $`M_i`$ 的法空间为 $`U_i`$，其秩和由 $`\dim B=(s-1)-s/2=s/2-1`$ 仍取极大。选私有频率坐标 $`\beta_i=\xi(p_i)`$ 并平移其原点，可把保留胞元写成 $`M_i\cap\{\beta_i=0\}`$。$`k=0`$ 直接为单叶，$`k=1`$ 的母底为零维。

### 2. 补半与成对交错

对任一已删胞元 $`D`$，记其私有法向投影的秩为 $`q`$，母底的仿射投影为 $`S`$。有 $`\mathrm{codim}_{B^*}S=k-q`$。若 $`S`$ 触及母胞元 $`M_i`$，$`D`$ 在该母区的原像必须满足 $`\beta_i=1`$，所以私有坐标的第 $`i`$ 个单位法向在 $`D`$ 的私有法向投影中。这是因为 $`D`$ 的所有非空私有纤维有共同方向，且该方向消去第 $`i`$ 个坐标。写 $`j`$ 为触及数，上式给 $`j\le q`$。另一方面，$`S`$ 包在这 $`j`$ 个母胞元之并，其密度给 $`2^{q-1}\le j`$。显然 $`j\ge1`$，所以 $`q=1`$ 或 $`2`$，且 $`j=q`$ 并且端点密度取等。

$`q=1`$ 时 $`S=M_i`$，$`D`$ 恰补覆盖 $`\beta_i=1`$ 的半区。$`q=2`$ 时 $`S=M_i\sqcup M_j`$ 为同一仿射空间的两个互补超平面，故 $`U_i=U_j`$。私有法向投影由第 $`i,j`$ 两坐标生成，$`D`$ 给出 $`\beta_i,\beta_j`$ 在 $`S`$ 上的仿射图。各母半区上自身私有位恒一，另一位也为常数，因为一个在一侧常值的仿射位在平行另一侧也常值。故 $`D`$ 恰覆盖每个剩余半区的一半。

若一个母胞元 $`M_i`$ 无标准补半，它的剩半恰由两个这样的胞元覆盖。若它们分别配到 $`j,j'`$ 且 $`j\ne j'`$，在 $`M_i`$ 上它们分别限制独立坐标 $`\beta_j,\beta_{j'}`$，故必重叠。于是伙伴唯一，两个胞元在两侧的固定值都互补。反向任取极大母分割，在法空间相同的母胞元之间取不交匹配。未配处加标准二分，配对处取一组互补交错。所得胞元全覆盖、等余维，保留部分的法向已经生成 $`B`$ 和全部新私有坐标，故仍取极大秩。

### 3. 树构造和仿射唯一性

从单叶归纳。每个独立节点保存其祖先规定的法向。两叶所在路径若在四叉节点分离，该节点的不同法平面保证两叶法空间不同。若在二叉节点分离且至少一叶还向下，其后代私有方向只属于一侧，因此两叶法空间也不同。相同法空间的叶恰为某个二叉节点的两个叶子，特别是相同法空间类大小至多为二。故第 2 节匹配的母对恰是一个旧二叉节点的双叶。将其一个旧坐标 $`\delta`$ 和两个新坐标 $`\beta_i,\beta_j`$ 合成独立四叉节点。这个节点局部可选如下形式，四胞元分别为

```math
(\delta=0,\ \beta_i=0),\quad
(\delta=1,\ \beta_j=0),\quad
(\beta_i=1+\delta,\ \beta_j=\delta),\quad
(\beta_i=\beta_j=1).
```

未匹配母叶加二叉节点。反向树的每个内部节点贡献子数减一的独立秩，合计 $`s-1`$，且每条叶路径的余维为 $`k`$。

二叉根具有唯一的非零公共法向，重数 $`s`$，按它取值分两子。四叉根的最大重数为 $`s/2`$，恰六个根法向达到。任何含后代坐标的法向只见于一个根子，重数至多 $`s/4`$。故六方向张成的三维根法空间内在确定；它与各叶法空间的交分出四子。四路局部在仿射等价下唯一且可任意置换四子。三维二元空间的八点共有 105 个完美匹配，线方向总异或零。全平行有 7 种，两种方向各两线有 $`\binom72\cdot2=42`$ 种，因为在这两方向张成的两个仿射平面内，同一平面的两条线必须平行，余 56 种四线方向互异。一个逐条固定四线的仿射变换固定各方向，四方向张成三维，故线性部恒等，平移也为零。稳定子因而嵌入 $`S_4`$，而仿射群阶 1344，轨道至少 56，恰为 56，稳定子作用为整个 $`S_4`$。二叉局部也可交换两子。递归压缩各子便从分割内在重建无序树，反向独立配准根和各子即可实现同树的仿射等价。

**同法向两标签的差是内在的。** 若 $`T_i=T_j=T`$，上面的双叶描述给出

```math
 U=T\cap\sum_{\ell\ne i,j}T_\ell,\qquad \dim U=k-1 .
```

该双叶的最后一个私有法向不出现在别处。此前的每个祖先法空间都在其他叶法空间的和中，二叉时用另一子树，四叉时用其余三个局部法平面。故 $`U`$ 恰为双叶共享的祖先方向。若两胞元在 $`T`$ 上的标签为 $`\rho_i,\rho_j\in T^*`$，则 $`\rho_i+\rho_j`$ 为杀掉 $`U`$ 的唯一非零形式。对具有同一法空间族的任意分割，该对仍是双叶，祖先空间由上式唯一确定，故两标签之差也唯一。于是只要法空间族不变，即使全套胞元的指定值改变，该差仍不变。

### 4. 方向重数主序及其局限

重数列包含所有非零法向的重数，未出现方向补零。二叉根贡献一项 $`s`$，并将两子各自的重数列复制两次。四叉根贡献六项 $`s/2`$，并将四子各自的重数列复制四次。把一四叉节点替换为两层二叉并保留四子树，后代重数不变。该节点贡献由六项 $`s/2`$ 变成一项 $`s`$ 和四项 $`s/2`$，即将两项 $`s/2`$ 合并；若有祖先，按祖先法空间在各陪集上复制该合并。因此任意降序部分和不超过全二叉树，其深度 $`d`$ 贡献 $`4^d`$ 项、每项重 $`2^{k-d}`$，$`0\le d<k`$。若有四叉节点，平方和严格较小，故重数列等号恰为全二叉树。

仅重数列不能识别一般树。记 $`T`$ 为 $`k=2`$ 的全二叉树，$`Q`$ 为该阶四叉树，$`b(-,-)`$ 表二叉合并，则在 $`k=4`$，

```math
b\bigl(b(T,T),b(Q,Q)\bigr)
\quad\text{与}\quad b\bigl(b(T,Q),b(T,Q)\bigr)
```

树不同而重数列相同。仿射等价须用内在根分组继续递归。

### 5. 完全整拆谱和分解自由度

令 $`A`$ 普通单位谱的 Walsh 幅值为 $`m=2^h`$，支撑仿射秩 $`2m-2`$，且已有完全整拆。各余维 $`h`$ 整胞元的逆变换符号协变，平方范数为 $`m`$，各系数模至多一，故恰支撑在一张带号 $`m`$ 平面 $`P_i=a_i+T_i`$。逆提取与原谱正交投影，逐点整数与单位约束使各物理支撑不交。写 $`W=\sum_iT_i`$。压缩物理空间后

```math
2m-2\ \le\ \dim W+(m-1)\ \le\ (m-1)+(m-1).
```

故法向分割极大，且模 $`W`$ 的 $`m`$ 个仿射标签独立。反向取任意上述法向分割和模 $`W`$ 仿射独立的标签，给每张平面对应胞元字符和任意常号。其变换支撑在互斥胞元，故叠加给普通等号谱。仿射独立的标签可选为补空间标准基和零，平移、全局常号及补空间字符可配准各谱块常号。因此给定分解时，分割的仿射等价类就是带分解谱的等价类。

任意另一个带号 $`m`$ 平面投到模 $`W`$ 的仿射标签集，像至多是一条线。若像一点，该平面就是原块；像两点 $`i,j`$ 时，公共半面方向 $`U\subset T_i\cap T_j`$ 有维 $`h-1`$，且两原符号字符在 $`U`$ 必须相同。不交频率胞元在交法空间上冲突。因此只能 $`T_i=T_j`$，且 $`U`$ 是两字符之差的核。每个同法空间类至多两张原平面。若取它们交错，则每块被切成两个 $`U`$ 半面，两个互补跨块平面凑成一种替代，有两种配对取法。它们仍为整频率胞元，因为其独立变换与 $`A`$ 在该胞元的内积饱和。同一次重组中的各提取物理支撑不交，故对应频率胞元不交。故若有 $`b`$ 个双叶二叉节点，一个谱恰有 $`3^b`$ 种完全分解。该谱内任一带号 $`m`$ 平面都可补进一种完全分解，因为跨块平面可配其互补跨块平面。换分解只把相应节点的最后一个二叉法向替换为一个跨两原标签的新方向，其他节点不变。多个替代方向模 $`W`$ 为互不相交标签对之和，线性独立。故带号谱本身的无序树也确定，完成自然仿射及整体常号与字符调号下的分类。

树类数 $`N_0=N_1=1`$，对 $`k\ge2`$ 有

```math
N_k=\binom{N_{k-1}+1}{2}+\binom{N_{k-2}+3}{4}.
```

特别地 $`N_2=2,N_3=4,N_4=15,N_5=155`$。普通谱的同样计数适用于完全整拆类。分类不蕴含任意普通等号谱存在完全整拆，亦不蕴含找到一张带号平面即可将余部拆完。

<a id="en"></a>

## English

**Theorem.** Let $`s=2^k`$ codimension-$`k`$ affine cells partition a binary space and let their normal spaces span dimension $`s-1`$. After compression to the dual of this span, the partitions are exactly those constructed from trees with binary and four-way internal nodes. Distinct nodes use independent coordinate spaces. A binary node uses one dimension and two parallel halves. A four-way node uses three dimensions and a partition into four affine lines of distinct directions. Every root-to-leaf path has weighted depth $`k`$, counting binary steps once and four-way steps twice. The unordered tree classifies the partition up to affine equivalence.

The descending list of nonzero normal-direction multiplicities is majorized by the entirely binary tree. For ordinary signed unit extremizers of amplitude $`m=2^h`$ already completely split into $`m`$ codimension-$`h`$ integral cells, the same unordered trees classify the arrays under affine equivalence with an overall sign and character modulation. This array classification assumes complete splitting.

### 1. Rank-preserving deletion and the parent partition

Write $`T_i`$ for the cell normals. At a stage with $`t`$ cells, keep only the equations on $`T_i\cap\sum_{j\ne i}T_j`$. These enlarged cells remain disjoint since each pair's conflicting common normal remains. Thus some retained space has dimension at least $`\lceil\log_2 t\rceil`$. Deleting that cell costs at most $`k-\lceil\log_2t\rceil`$ dimensions, and the whole deletion budget sums to $`s-1`$. In particular, delete without rank loss to $`t=s/2`$. If one retained space there had dimension $`k`$, it could be deleted at zero cost and the same budget continued, yielding strictly less than $`s-1`$, a contradiction. Thus all

```math
U_i=T_i\cap\sum_{j\ne i}T_j
```

have dimension at most $`k-1`$. The enlarged cells have densities at least $`2^{-(k-1)}`$, so equality holds individually and they partition. Let $`B=\sum_iU_i`$ and take $`p_i\in T_i\setminus U_i`$. For each $`i`$ one has $`B\subseteq\sum_{j\ne i}T_j`$, so the $`p_i`$ are linearly independent modulo $`B`$. The parent cells $`M_i`$ on $`B^*`$ have normals $`U_i`$ and again attain the maximal rank $`\dim B=(s-1)-s/2=s/2-1`$. Translating the private frequency coordinates $`\beta_i=\xi(p_i)`$ makes the retained cell $`M_i\cap\{\beta_i=0\}`$. The base case $`k=0`$ is a leaf; for $`k=1`$ the parent has dimension zero.

### 2. Complementary halves and paired interleaving

For a deleted cell $`D`$, write $`q`$ for the rank of its private normal projection and $`S`$ for its affine projection to the parent base. Then $`\mathrm{codim}_{B^*}S=k-q`$. If $`S`$ touches $`M_i`$, the part of $`D`$ over $`M_i`$ must satisfy $`\beta_i=1`$. The private nonempty fibres of $`D`$ have one common direction, so that direction annihilates the $`i`$th coordinate and the private normal projection contains the $`i`$th coordinate normal. For $`j`$ touched cells this gives $`j\le q`$. Because $`S`$ lies in the union of the $`j`$ parent cells, densities give $`2^{q-1}\le j`$. As $`j\ge1`$, one has $`q=1`$ or two, $`j=q`$, and equality in the density comparison.

When $`q=1`$, $`S=M_i`$ and $`D`$ fills the complementary half $`\beta_i=1`$. When $`q=2`$, $`S=M_i\sqcup M_j`$, and its two complementary hyperplanes have $`U_i=U_j`$. The private normal projection is generated by the two coordinate normals. The equations of $`D`$ give affine functions for $`\beta_i,\beta_j`$ on $`S`$. A bit constant on one half of $`S`$ is also constant on the parallel half. Thus the cell fixes the other bit on each mother half and uses exactly half of the remaining private half in each.

If $`M_i`$ has no standard complement, its remaining half is covered by exactly two interleaved cells. Were their partner indices $`j,j'`$ different, they would impose conditions on independent private coordinates $`\beta_j,\beta_{j'}`$ over $`M_i`$ and intersect. Hence the partners agree and the two bit choices are complementary on each side. Conversely, take any maximal parent partition and match disjoint pairs of equal-normal parent cells. Apply standard bisection to unmatched cells and complementary interleaving to each matched pair. This partitions with the required codimension. The retained cells' normals already span the parent base and all new private coordinates, giving maximal rank.

### 3. Tree construction and affine classification

Induct from a leaf. Every independent node retains its ancestor normal equations. Two leaves separating at a four-way node have distinct local normal planes. Two leaves separating at a binary node with a further descendant on either side differ on a private descendant direction. Thus leaves with the same normals are precisely a binary node's two leaf children, so equal-normal classes have size at most two. Each paired parent from §2 is such a sibling pair in the parent tree. Combine its binary coordinate $`\delta`$ and the two new coordinates $`\beta_i,\beta_j`$ into one independent four-way node. One local choice is

```math
(\delta=0,\ \beta_i=0),\quad
(\delta=1,\ \beta_j=0),\quad
(\beta_i=1+\delta,\ \beta_j=\delta),\quad
(\beta_i=\beta_j=1).
```

Extend unmatched parent leaves by binary nodes. Conversely, each independent internal node contributes its arity minus one to rank, giving total $`s-1`$, and each leaf path has codimension $`k`$.

A binary root has one common nonzero normal of multiplicity $`s`$, and its two values identify the children. A four-way root has maximum multiplicity $`s/2`$, attained exactly by its six root directions. A direction involving any descendant coordinate occurs in one root child only and has multiplicity at most $`s/4`$. The span of those six directions recovers the three-dimensional root normal space. Intersecting it with each leaf normal space distinguishes the four children. The local four-way partition is unique under affine equivalence and permits every permutation of its children. Of the 105 perfect matchings on the eight points, the directions have XOR zero. Seven are parallel and $`\binom72\cdot2=42`$ have two directions occurring twice, leaving 56 with four distinct directions. In the two-direction case, each four-point coset of their span must use two parallel lines, which accounts for the factor of two. An affine map fixing each of these four lines fixes their directions, which span dimension three, hence has identity linear part and zero translation. The stabilizer embeds in $`S_4`$. The affine group has order 1344, so the orbit has size at least 56, hence exactly 56, with stabilizer inducing all of $`S_4`$. The binary local action also swaps its two children. Recursively compressing the child partitions recovers the unordered tree. Conversely, independent affine maps on the local root coordinates and the children give equivalence for equal trees.

**Equal-normal pairs.** For $`T_i=T_j=T`$ we have $`U=T\cap\sum_{\ell\ne i,j}T_\ell`$ of dimension $`k-1`$. This is exactly the span of ancestor normals, since the last private direction occurs nowhere else and the other children of any ancestor span its local normal space. Any partition with the same normal spaces retains this sibling pair and its intrinsically defined ancestor space. The difference $`\rho_i+\rho_j`$ of the labels on $`T`$ is the unique nonzero form on $`T`$ vanishing on $`U`$, unchanged under any reassignment of cell values with the same family of normal spaces.

### 4. Direction majorization and its limit

The multiplicity vector records nonzero normal directions and pads absent directions by zeros. A binary root contributes one entry $`s`$ and two copies of each child vector. A four-way root contributes six entries $`s/2`$ and four copies of each child vector. Replace a four-way node by two binary levels without changing its four subtrees. The descendants' contributions are preserved. The node's contribution changes from six entries $`s/2`$ to one entry $`s`$ and four entries $`s/2`$, merging two equal entries. At a non-root node, the same merger occurs independently for each ancestor-normal offset. All descending prefix sums are therefore bounded by the entirely binary vector, with $`4^d`$ entries of value $`2^{k-d}`$ at depth $`d=0,\ldots,k-1`$. A four-way node causes a strict loss in the sum of squares, so equality of vectors characterizes the entirely binary case.

The multiplicity vector alone does not classify general trees. Let $`T`$ be the entirely binary order-two tree, $`Q`$ the order-two four-way tree, and $`b(-,-)`$ binary composition. At order four, the trees

```math
b\bigl(b(T,T),b(Q,Q)\bigr)
\quad\text{and}\quad b\bigl(b(T,Q),b(T,Q)\bigr)
```

differ while their multiplicity vectors agree. The intrinsic root grouping and its recursion are needed.

### 5. Fully split arrays and the freedom to decompose

Let an ordinary signed unit array have Walsh magnitude $`m=2^h`$, affine support rank $`2m-2`$, and a complete integral splitting. The inverse transform of each codimension-$`h`$ cell has character covariance, squared norm $`m`$, and coefficients bounded by one. Its physical support is exactly one signed $`m`$-flat $`P_i=a_i+T_i`$. Each extraction is an orthogonal projection of the full array. Integrality and the unit coordinates imply that the physical supports are disjoint. Put $`W=\sum_iT_i`$. In the compressed physical space,

```math
2m-2\ \le\ \dim W+(m-1)\ \le\ (m-1)+(m-1).
```

Thus the normal partition is maximal and the $`m`$ affine labels modulo $`W`$ are independent. Conversely, take any such normal partition and affinely independent labels modulo $`W`$. Give each plane the character of its cell and an arbitrary constant sign. Their transforms occupy disjoint cells and sum to an ordinary extremizer. The independent labels can be the standard basis and zero in a complementary space. A translation, a constant sign and a character on that complement normalize every plane sign. For a fixed decomposition, equivalence of the normal partitions therefore gives equivalence of the arrays with their decompositions.

Any other signed $`m`$-flat projects to an affine space within the independent labels modulo $`W`$, so its image is a point or a line. For a point it equals an original plane. For two labels $`i,j`$, its two halves have a common direction $`U\subset T_i\cap T_j`$ of dimension $`h-1`$, and the two original characters agree on $`U`$. The disjoint frequency cells conflict on the intersection of their normal spaces. Hence $`T_i=T_j`$ and $`U`$ is the kernel of the character difference. Equal-normal classes have size at most two. For a pair, cut both planes into two $`U`$ halves. There are two complementary cross-pairings, each giving an alternate pair of signed $`m`$-flats. Each yields an integral cell, since the inner product with $`A`$ saturates the bound on its own spectral cell. Disjoint signed planes give disjoint spectral cells by orthogonality. Thus with $`b`$ binary nodes having two leaf children, the array has exactly $`3^b`$ complete decompositions. Every signed $`m`$-flat in such an array extends to a complete decomposition, since a crossing flat can be paired with its complementary crossing flat. A swap only replaces the associated final binary direction by a new direction across the two physical labels. All other nodes are unchanged. Simultaneous new directions modulo $`W`$ are independent sums of disjoint pairs of independent affine labels. Hence the unordered tree is intrinsic to the array itself, giving the claimed classification under affine maps with an overall sign and character modulation.

The numbers of tree classes satisfy $`N_0=N_1=1`$ and, for $`k\ge2`$,

```math
N_k=\binom{N_{k-1}+1}{2}+\binom{N_{k-2}+3}{4}.
```

In particular $`N_2=2,N_3=4,N_4=15,N_5=155`$. The same counts apply to the completely split array classes. The classification does not establish complete splitting of arbitrary ordinary extremizers, or extend a single extracted signed flat to a complete split.
