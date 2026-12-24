# 第五十九章　加叶图面环的末端 Betti 数：极大独立集就是 Artinian 约化的底座

上一章证明加叶图 $W(H)$ 的面环总是 Cohen–Macaulay，还构造了一个很简单的 Artinian 约化，其基由原图全部独立集标记。这里可以进一步说明自由分解的末端长什么样：在这个有限维代数中，哪些元素被所有次数一的变量同时杀掉？对单个基单项式而言，这恰是不能再向独立集中添加任何顶点的条件。令人满意的是，不同基单项式的线性组合也不会产生新的隐藏终止元素。这意味着不是只有最大独立集，而是原图中每个极大独立集都在最后一个自由模里留下准确的一个生成元，并且其大小决定该生成元的移位。

## 59.1 Artinian 约化的底座由极大独立集组成

设上一章的 $R$ 是 $W(H)$ 的面环，$H$ 的顶点数为 $n$。令
$$
 A=R/(l_1,\ldots,l_n)
   =K[x_1,\ldots,x_n]/(x_i^2,\ x_ix_j:\{i,j\}\in E(H)).
$$
记 $A_+=\bigoplus_{d>0}A_d$，它是这个有限维分次代数的极大理想。底座（socle）定义为
$$
 \operatorname{Soc}(A)=(0:_A A_+)
     =\{a\in A:x_i a=0\text{ 对所有 }i\}.
$$
最后一等式因为 $A$ 在次数一由 $x_i$ 生成。

对独立集单项式 $x_I$，若 $i\in I$，因 $x_i^2=0$，乘 $x_i$ 得零；若 $i\notin I$ 但与 $I$ 中某点相邻，包含边关系也使其为零；只有当 $i$ 可合法加入 $I$ 时，乘积为另一个非零基元 $x_{I\cup\{i\}}$。所以 $x_I$ 属于底座当且仅当 $I$ 是极大独立集。

再考虑任一线性组合 $a=\sum_I c_I x_I$。固定 $i$ 时，所有非零乘积 $x_i x_I$ 都来自未含 $i$ 的独立集，且其支集 $I\cup\{i\}$ 彼此不同，所以不同项不会在乘 $x_i$ 后发生抵消。因此如果某个系数 $c_I$ 非零且 $I$ 不是极大独立集，选一个可加入的点 $i$ 后就有 $x_i a\ne0$。故
$$
 \operatorname{Soc}(A)_d
 =\bigoplus_{\substack{I\text{ 为 }H\text{ 的极大独立集}\\|I|=d}}Kx_I .
$$
这并非只给出底座最高次数，而是给出了每个次数的完整基。

## 59.2 从底座到末端 Betti 数

先解释为何上述 Artinian 约化保留原商环的极小自由分解的分次 Betti 数。将上一章的换元用于原多项式环，记
$$
 S=T[x_1,\ldots,x_n],\qquad S'=S/(l_1,\ldots,l_n).
$$
令 $F_\bullet$ 为 $R$ 在 $S$ 上的分次极小自由分解。由于 $l_1,\ldots,l_n$ 在 $S$ 本身以及 $R$ 上均为正则序列，以它们为参数的 Koszul 复形直接给
$$
 \operatorname{Tor}_i^S(R,S')=0 \quad(i>0),
 \qquad R\otimes_S S'=A.
$$
因此 $F_\bullet\otimes_S S'$ 是 $A$ 的自由分解。原极小分解的微分矩阵条目均位于正次数极大理想，取线性参数的商后仍在 $S'$ 的正次数极大理想内（允许变成零）；故所得分解仍然极小，且每个自由直和项保留原次数移位。所以
$$
 \beta_{i,j}^{S}(R)=\beta_{i,j}^{S'}(A).
$$

此外 $S'\cong K[x_1,\ldots,x_n]$，用变量的 Koszul 复形计算 $\operatorname{Tor}^{S'}(A,K)$。其最高同调次数为 $n$；最高链项的元素可以写为
$$
 a\,e_1\wedge\cdots\wedge e_n,\qquad a\in A.
$$
它的边界为各 $x_i a$ 乘相应的不同基楔积，故为零当且仅当所有 $x_i a=0$。没有比 $n$ 更高的链项，因此最高次同调恰是底座，次数整体增加 $n$。结合上一节，得到
$$
 \boxed{\displaystyle
 \beta_{n,n+d}^{S}(R)
 =\#\{I:I\text{ 是 }H\text{ 的极大独立集},\ |I|=d\}.}
$$
这是原环末端的全部 Betti 数：因为 $R$ 的深度及维数为 $n$、原多项式环有 $2n$ 变量，Auslander–Buchsbaum 公式给 $\operatorname{pd}_S R=n$。

还可以读出正则度。设 $D=\alpha(H)$，则 $A$ 在次数 $D$ 非零且更高次数为零。Koszul 复形的第 $i$ 项总次数最多 $D+i$，所以所有 Betti 位置满足 $j-i\le D$。一个最大独立集又必是极大独立集，上一公式给 $\beta_{n,n+D}\ge1$，故
$$
 \operatorname{reg}_S R=\alpha(H).
$$

## 59.3 Type、level 与 Gorenstein 情形

对 Cohen–Macaulay 的标准分次多项式环商，末端自由模的总秩称为 Cohen–Macaulay type；末端自由模所有非零生成元移位相同，则称其为 level。由末端 Betti 公式，
$$
 \operatorname{type}R
   =\#\{H\text{ 的极大独立集}\},\qquad
 R\text{ 为 level}\iff H\text{ 为良覆盖}.
$$
当 type 为一时，Cohen–Macaulay 环是 Gorenstein（也可由其 Artinian 正则参数约化的底座一维来判别）。在这里，type 为一当且仅当原图只有一个极大独立集。若原图有边 $ij$，分别取含 $i$ 与含 $j$ 的极大独立集，二者因 $i,j$ 不可能同选而不同。故此时 type 至少二。反过来，无边图的唯一极大独立集就是全部顶点。所以 $R$ 为 Gorenstein 当且仅当原图无边；这也正对应加叶图变成 $n$ 条不交边，边理想由互不相干的二次单项式组成的完全交。

例如 $H$ 是三点路径，其极大独立集恰是 $\{2\}$ 与 $\{1,3\}$。于是 $W(H)$ 商环的末端 Betti 数为 $\beta_{3,4}=\beta_{3,5}=1$，type 为二，正则度为二，并不是 level。注意 $W(H)$ 自身良覆盖始终成立，且自身面环始终 Cohen–Macaulay；但 level 的判别取决于**原图** $H$ 的极大独立集大小是否一致，而不是加叶图自身的良覆盖性。

## 习题

<div data-mb-exercise="ch59-ex01">

原图为星图 $K_{1,a}$，$a\ge2$。列出其极大独立集，计算加叶图面环的投射维数、末端非零 Betti 数、type 与正则度，并判断是否 level。

</div>

<div data-mb-exercise="ch59-ex02">

设原图为四点完全图。求所得加叶图的末端 Betti 数、type、正则度，判断 level 与 Gorenstein 性质。

</div>

<div data-mb-exercise="ch59-ex03">

设原图有三顶点，仅有一条边 $12$。计算 Artinian 约化的所有底座基元和次数，求加叶图的末端 Betti 数，并比较它与原图三点路径的末端 Betti 数。

</div>

<div data-mb-exercise="ch59-ex04">

证明在第59.1节中，不同基单项式的线性组合不可能通过相互抵消，成为不是极大独立集所张成的底座元素。要求明确写出固定一个变量后的注入性。

</div>

<div data-mb-exercise="ch59-ex05">

设原图 $H$ 是 $r$ 条完全不相交的边与 $z$ 个孤立顶点的并，$r,z\ge0$。求加叶图的末端 Betti、type、正则度，并确定何时 Gorenstein。

</div>
