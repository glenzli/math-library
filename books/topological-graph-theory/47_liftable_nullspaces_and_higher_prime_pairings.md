# 第四十七章　逐层提升零空间：用高阶配对分辨每一个素数幂

首阶提升只辨认哪些循环因子至少含两次素数。若还想区分四阶、八阶甚至更高的因子，就必须允许一个早期选好的整数代表随提升不断调整，而不能固定代表以后只检查它的像能被多少次整除。在每一层，由于某个向量已经能提升到当前模数，调整必须保留已有的整除性。把这些允许的调整全部收集起来，会得到与当前零空间正交的余项空间。由此产生一列有限域双线性型，逐层指出哪些方向到此为止，哪些方向还能继续提升。

## 47.1 可提升子空间与素数幂的个数

延续[首阶提升](46_critical_group_prime_nullspace_and_first_lifting_obstruction.md)的记号，$L$ 非奇异且对称。对整数 $k\ge1$，定义
$$
 N_k=\{\bar x\in\mathbb F_p^r:\text{存在整数 }x\text{ 代表它且 } Lx\in p^k\mathbb Z^r\}.
$$
它是一个线性空间，因为满足整除条件的代表可加、可取整数倍。显然 $N_1$ 就是上一章的 $N$，而 $N_{k+1}\subseteq N_k$。

设 $a_i$ 是 $L$ 的 Smith 不变量因子 $d_i$ 中素数 $p$ 的赋值，即 $p^{a_i}$ 整除 $d_i$ 但 $p^{a_i+1}$ 不整除。则
$$
 \dim N_k=\#\{i:a_i\ge k\}.
$$
确实，写 $L=P S Q$，其中 $S=\operatorname{diag}(d_1,\ldots,d_r)$，$P,Q$ 为整数可逆矩阵（行列式为正负一）。条件变为 $(Qx)_i$ 被 $p^{\max(k-a_i,0)}$ 整除。约化到模 $p$ 后，只有满足 $a_i\ge k$ 的坐标仍自由，且每个自由坐标都能取任意代表。因此各公式成立。由此可恢复整个 $p$ 主部分：恰好具有阶 $p^k$ 的循环因子有 $\dim N_k-\dim N_{k+1}$ 个，群阶中 $p$ 的赋值是 $\sum_{k\ge1}\dim N_k$。

## 47.2 高阶配对直接指出下一层

取 $\bar x,\bar y\in N_k$，分别选满足 $Lx,Ly\in p^k\mathbb Z^r$ 的整数代表，定义
$$
 \beta_k(\bar x,\bar y)=\frac{x^\mathsf T Ly}{p^k}\bmod p.
$$
若换掉 $x$，改变量为 $pu$，而 $Ly/p^k$ 已经整数，故配对值不变；换掉 $y$ 时从对称性得到同样结论。于是它是良定义的对称双线性型。

**定理。** 对每个 $k\ge1$，$\operatorname{rad}\beta_k=N_{k+1}$。特别地，$N_k/N_{k+1}$ 上诱导出非退化对称型。

**证明。** 固定 $y$ 的代表，所有模 $p$ 相同且仍满足本层整除条件的代表为 $y+pu$，其中 $Lu$ 必须被 $p^{k-1}$ 整除。故它能提升到下一层等价于让 $Ly/p^k$ 的余项被这类调整消掉。定义允许调整产生的余项空间
$$
 R_{k-1}=\left\{\overline{Lu/p^{k-1}}:u\in\mathbb Z^r,\ Lu\in p^{k-1}\mathbb Z^r\right\}.
$$
它等于 $N_k^\perp$。一方面，若 $\bar x\in N_k$，则可用 $Lx$ 被 $p^k$ 整除的代表来检验余项：
$$
 x^\mathsf T Lu/p^{k-1}=(Lx)^\mathsf T u/p^{k-1}\equiv0\pmod p.
$$
因此 $R_{k-1}\subseteq N_k^\perp$。另一方面，在上节的 Smith 坐标中，令 $v=Qu$，则 $d_i v_i/p^{k-1}$ 模 $p$ 可以自由变化，当且仅当 $a_i\le k-1$；否则必为零。这些自由坐标再经可逆的 $\bar P$ 作用，故 $\dim R_{k-1}=r-\dim N_k$，证明了等号。

现在提升条件即 $-\overline{Ly/p^k}\in R_{k-1}=N_k^\perp$，这恰是 $\beta_k(\bar x,\bar y)=0$ 对所有 $\bar x\in N_k$ 成立。于是根基就是下一层。取商消去全部根基以后，对称型自然非退化。

## 47.3 本层停下的方向怎样读出群结构

设临界类 $[D]$ 的阶整除 $p^k$，则由 $p^kD=Lx$ 可取整数代表 $x$ 并得到 $\bar x\in N_k$；反过来，每个满足本层整除性的整数代表也给出一个这样的临界类 $[Lx/p^k]$。取 $E=Ly/p^k$ 同理，原分数配对满足
$$
 p^{k-1}\langle[D],[E]\rangle_G
 =\frac{x^\mathsf T Ly}{p^{k+1}}\bmod\mathbb Z
 =\frac{\beta_k(\bar x,\bar y)}p\bmod\mathbb Z.
$$
即高阶型所读出的并不是另一个任意构造的群阶，而是原配对在适当阶的类上放大后的最末分数信息。它的秩就是恰好具有 $p^k$ 阶的循环因子个数；若等于零，表示这一层没有因子停下，而不是表示后面没有更高阶因子。

例如完全二分图 $K_{4,6}$ 的临界群由[显式呈示](44_complete_bipartite_critical_groups_and_resistances.md)分解为两个六阶、四个四阶和一个二十四阶的循环因子。取 $p=2$，各因子中二的赋值分布为两个一、四个二和一个三；故三层的维数为 $7,5,1$，第四层为零。对应三层 $\beta_k$ 的秩恰为 $2,4,1$。全部维数之和为十三，即群阶中二的赋值；仅凭第一层维数七则无法得出这个数。

## 习题

<div data-mb-exercise="ch47-ex01">

对对称整数矩阵 $L=\operatorname{diag}(3,9,18,24)$ 取 $p=3$，列出全部非零 $N_k$ 与各个 $\beta_k$ 的矩阵，读出三主部分。

</div>

<div data-mb-exercise="ch47-ex02">

对完全二分图 $K_{3,6}$ 的临界群取 $p=3$，求各个 $N_k$ 的维数、各 $\beta_k$ 的秩以及群阶中三的赋值。

</div>

<div data-mb-exercise="ch47-ex03">

在圈 $C_{p^a}$ 中，假定 $p^a\ge3$，取 $x_i=i$ 的代表。列出各层 $\beta_k(\bar x,\bar x)$ 的值，并解释最后一层的形式为何非退化。

</div>

<div data-mb-exercise="ch47-ex04">

比较在一个顶点粘合两个圈的两张图：第一张圈长为九与三，第二张圈长都为九。取 $p=3$，为什么它们第一层维数相同、下一层却不同？求各层型的秩。

</div>

<div data-mb-exercise="ch47-ex05">

取 $L=\begin{bmatrix}6&-2\\-2&6\end{bmatrix}$、$p=2$。给出从第二层直至第四层可用的整数代表，并在第四层直接算出非零配对值。结合第一层，读出此矩阵所定义的临界群的二主部分。

</div>
