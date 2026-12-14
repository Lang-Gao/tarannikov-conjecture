# 由极值谱恢复无序树 / Recovering the unordered tree from a spectrum

[总览 / Overview](../README.md) · [中文](#zh) · [English](#en) · [Lean](../Tarannikov/RecoverTree.lean)

<a id="zh"></a>

## 中文

**结论。** 对每棵根到叶加权深度均为 $`h`$ 的无序二叉、四叉树，可以构造幅值 $`m=2^h`$、仿射秩 $`2m-2`$ 的普通谱。从构造结果的无符号支撑就能恢复原树。构造、区分、计数均已在 Lean 中证明。任意极值谱属于此族的必要性由[完整分解手证](07-Splitting.md)给出。

### 1. 从树到谱

给每个叶子一个独立标签位，给每个内节点独立分配一位或三位，分别对应二叉和四叉。叶子数为 $`m`$，内节点贡献的总位数为 $`m-1`$，因为每个节点贡献子女数减一。零阶只含一个叶子。对叶 $`i`$，只把第 $`i`$ 个标签位置一，然后沿路径在每个节点任选局部坐标 $`y`$。以下表列出添加到物理点的局部向量与符号指数。所有位运算在 $`\mathbb F_2`$ 中进行，最后符号为 $`(-1)`$ 的指数总和次幂。

| 节点 | 子支 | 物理向量 | 符号指数 |
|---|---|---|---|
| 二叉 | 0 | $`y`$ | $`0`$ |
| 二叉 | 1 | $`y`$ | $`y`$ |
| 四叉 | 0 | $`(u,v,0)`$ | $`0`$ |
| 四叉 | 1 | $`(u,0,v)`$ | $`u`$ |
| 四叉 | 2 | $`(u+v,u,v)`$ | $`u`$ |
| 四叉 | 3 | $`(0,u,v)`$ | $`u+v`$ |

四叉取 $`y=(u,v)`$。每张叶平面有 $`m`$ 个单位点，共 $`m^2`$ 个点。标签总和为一，可删第一标签位，余下 $`2m-2`$ 位给出无冗余坐标。该删除在标签和为一的超平面上是仿射同构，其线性部在标签和为零的差向量空间上单射。因此可以在删除前计算所有点对的等和关系和重数。各叶均含路径的零向量，所有叶内差张满全部节点坐标，叶间差再给 $`m-1`$ 维，故秩正确。取局部频率 $`(a,b,c)`$ 时，四个局部和的非零条件依次为

```math
(a,b)=(0,0),\quad(a,c)=(1,0),\quad(a+b,a+c)=(1,0),\quad(b,c)=(1,1).
```

恰一项满足，局部和为四。二叉恰一子支的和为二。递归即得恒幅 $`m`$。这正是[分割定理](05-Partition.md)的局部标准型。换序、根坐标变换引入的符号和叶标签的选择可由该定理第 3、5 节的配准消去。由[完整分解](07-Splitting.md)定理 B，每个普通极值谱经压缩及允许的等价变换可取此形式。

### 2. 从支撑到树

对两点 $`x,y`$ 定义有序重数

```math
N(x,y)=\#\{(a,b)\in S^2:a+b=x+y\}.
```

对不同点使用 $`d(x,y)=\min(2m,N(x,y))`$，同点定义 $`d(x,x)=2m`$。此量仅依赖哪些点对具有相同的和，任意仿射换元均保持它。下文的重数不用于表示距离。

在根的不同子支中取两点。独立的子树标签迫使另一对来自同样的两支，并保留去掉根坐标后的两个子树点。固定顺序后，局部映射的两个像空间交于一维，所以同一和有两种取法。交换两点再乘二，得 $`N=4`$。根权记作 $`k=1`$ 或 $`2`$。同支两点去掉根坐标后投到 $`r,s`$，若 $`r\ne s`$，则另一对仍在该支，且每个子树表示有 $`2^k`$ 个根坐标表示。若 $`r=s`$ 且 $`x=y`$，按定义 $`d=2m`$。若 $`r=s`$ 而 $`x\ne y`$，差向量仅在根坐标上非零。二叉两支的像相同。四叉的四个像平面分别由 $`Z,Y,X+Y+Z,X`$ 的核给出，任三个形式线性独立。因此每个像平面与其余三个的交线互异，穷尽该平面内三个非零向量。故这种差在两种节点上都恰有两支可以实现，每支有 $`4^{h-k}`$ 个子树点可重复，每点给 $`2^k`$ 个表示。由于 $`h\ge k`$，有 $`N=2\cdot4^{h-k}\cdot 2^k\ge2m`$。由此

```math
d_{\mathrm{root}}(x,y)=
\begin{cases}
4&\text{不同支},\\ 2^k d_{\mathrm{child}}(r,s)&\text{同支}.
\end{cases}
```

深度为零时取值二，深度至少一时取值至少四。根高 $`h\ge2`$ 时，同支当且仅当 $`d>4`$。于是可直接按这个阈值把支撑分成两组或四组，再把组内数值除以 $`2^k`$ 递归。投影后同一子点会出现多次，允许保留这些重复点。Lean 的 Related 用双边全覆盖的关系处理这些拷贝。高零和高一各只有一种树。因此不同树甚至不能有保持全部点对等和关系的支撑双射。

### 3. 计数口径

用 $`T_h`$ 表示树的数量。空路径与唯一的二叉步给出 $`T_0=T_1=1`$。根子树是可重复、无序的多重集，故 $`h\ge2`$ 时

```math
T_h=\binom{T_{h-1}+1}{2}+\binom{T_{h-2}+3}{4}.
```

$`T_5=\binom{16}{2}+\binom{7}{4}=155`$。Lean 无条件证明这 155 类均存在且互异。由第 7 章手证的覆盖性可得恰为 155 类。在 Lean 中，encode_extreme 把任意极值谱表示为 Packet，Portrait.realize 把任意 Packet 实现为极值谱。Iso 就是第 9 章允许重新编号的等价。由此第 7 章定理 B 给出 count_if_exhaustive 的显式前提 Exhaustive。机器证明的下界与带前提的计数定理可分别检查。

<a id="en"></a>

## English

**Result.** Every unordered binary and four-way tree of common weighted leaf depth $`h`$ gives a unit spectrum of magnitude $`m=2^h`$ and affine rank $`2m-2`$. Its unsigned support determines the tree. Construction, distinction and tree counting have Lean proofs. The [written splitting argument](07-Splitting.md) establishes that these representatives cover all extremizers.

### 1. From a tree to a spectrum

Allocate one independent label bit to each leaf. Allocate one or three independent bits to each binary or four-way internal node. There are $`m`$ leaves. The internal nodes use $`m-1`$ bits, since each contributes its number of children minus one. At height zero there is just one leaf. For leaf $`i`$, set only label $`i`$ to one and choose a local variable $`y`$ independently at every node on the path. The following table gives the local vector and sign exponent. All bits are in $`\mathbb F_2`$. Raise $`-1`$ to the sum of the exponents.

| Node | Child | Physical vector | Sign exponent |
|---|---|---|---|
| Binary | 0 | $`y`$ | $`0`$ |
| Binary | 1 | $`y`$ | $`y`$ |
| Four-way | 0 | $`(u,v,0)`$ | $`0`$ |
| Four-way | 1 | $`(u,0,v)`$ | $`u`$ |
| Four-way | 2 | $`(u+v,u,v)`$ | $`u`$ |
| Four-way | 3 | $`(0,u,v)`$ | $`u+v`$ |

Here $`y=(u,v)`$ at a four-way node. Each leaf contributes $`m`$ unit sites, giving $`m^2`$ sites in total. Their label sum is one, so the first label bit can be dropped, leaving $`2m-2`$ coordinates. Deletion is an affine isomorphism on the label-sum-one hyperplane. Its linear part is injective on label-sum-zero differences, preserving pair-sum equalities and multiplicities. The zero path vector occurs on each leaf. Within-leaf differences span all internal coordinates, and the differences between labels add $`m-1`$ dimensions. For local frequency $`(a,b,c)`$ the four local sums are nonzero under the respective conditions

```math
(a,b)=(0,0),\quad(a,c)=(1,0),\quad(a+b,a+c)=(1,0),\quad(b,c)=(1,1).
```

Exactly one holds and the sum is four. At a binary node exactly one child contributes a sum of two. Recursion gives constant magnitude $`m`$. This is the local normal form of the [partition theorem](05-Partition.md). Its §§3 and 5 account for reordering, root coordinate changes, signs and label choices. Theorem B of the [splitting proof](07-Splitting.md) shows that every unit extremizer has this form after compression and the allowed equivalences.

### 2. From a support to a tree

For two sites define their ordered multiplicity

```math
N(x,y)=\#\{(a,b)\in S^2:a+b=x+y\}.
```

For distinct sites put $`d(x,y)=\min(2m,N(x,y))`$ and put $`d(x,x)=2m`$. These numbers depend only on the equalities of pair sums and are affine invariants. We use them as multiplicities.

For sites in different root branches the independent child labels force another representation to use the same two branches and the same two projected sites. In one order the two local image spaces intersect in a line, giving two local representations. Reversing the order doubles this to $`N=4`$. Let the root weight be $`k=1`$ or $`2`$. For sites in one child let $`r,s`$ be the projected sites. If $`r\ne s`$, every representation stays in this child and every child representation lifts in $`2^k`$ ways. If $`r=s`$ and $`x=y`$, then $`d=2m`$ by definition. If $`r=s`$ and $`x\ne y`$, only the root coordinates differ. Both binary branches have the same image. The four image planes at a four-way root are the kernels of $`Z,Y,X+Y+Z,X`$. Any three of these forms are independent, so the three lines of intersection in each plane are distinct and exhaust its three nonzero vectors. In either case exactly two branches realize this difference. Each has $`4^{h-k}`$ repeated child sites and $`2^k`$ representations per site. Thus $`N=2\cdot 4^{h-k}\cdot 2^k\ge2m`$ since $`h\ge k`$. Thus

```math
d_{\mathrm{root}}(x,y)=
\begin{cases}
4&\text{in distinct branches},\\ 2^k d_{\mathrm{child}}(r,s)&\text{in one branch}.
\end{cases}
```

The value is two at height zero and at least four at positive height. When $`h\ge2`$, two sites lie in the same branch exactly when $`d>4`$. This splits the sites into two or four groups. Divide the values within each group by $`2^k`$ and recurse. Several copies of a projected site may remain. The Lean relation Related is total on each side to allow these copies. Heights zero and one each have a unique tree. Distinct trees therefore admit no bijection of supports preserving all equalities of pair sums.

### 3. Counting

Write $`T_h`$ for the number of trees. The empty path and the single binary step give $`T_0=T_1=1`$. Children form an unordered multiset with repetition allowed. For $`h\ge2`$,

```math
T_h=\binom{T_{h-1}+1}{2}+\binom{T_{h-2}+3}{4}.
```

In particular $`T_5=\binom{16}{2}+\binom{7}{4}=155`$. Lean proves unconditionally that these 155 classes exist and are distinct. The written coverage proof in Chapter 7 gives exactly 155 classes. In Lean, encode_extreme represents every extremizer by a Packet, and Portrait.realize realizes every Packet by an extremizer. Iso is exactly the equivalence up to relabelling in Chapter 9. Thus Theorem B in Chapter 7 supplies the explicit Exhaustive hypothesis of count_if_exhaustive. Its conditional count and the unconditional lower bound can be inspected separately.
