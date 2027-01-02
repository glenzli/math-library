# 第一百四十九章　外向量的可分解性与楔积零化子

一个非零纯外积 $v_1\wedge\cdots\wedge v_k$ 唯一确定其因子张成的 $k$ 维子空间。但外幂空间的非零元素未必可写成单个纯外积。例如在四维空间中两个独立平面的有向面积外向量之和一般不可分解。本章先从给定外向量的楔积零化子出发，建立一般次数下的可分解判据。再对二向量给出平方外积判据以及对应的坐标恒等式。

## 149.1 非零纯外积及其楔积零化子

设 $V$ 为有限维实或复向量空间，$\dim V=n$，$1\le k\le n$。称非零 $\omega\in\bigwedge^kV$ 可分解，若存在 $v_1,\ldots,v_k\in V$ 使
$$
\omega=v_1\wedge\cdots\wedge v_k.
$$
此时 $v_1,\ldots,v_k$ 必线性无关，否则由交替多线性性可知外积为零。对任意非零 $\omega$ 定义楔积零化子
$$
W_\omega=\{v\in V:v\wedge\omega=0\}.
\tag{149.1}
$$
因为楔积对 $v$ 线性，$W_\omega$ 是线性子空间。

**命题 149.1（纯外积的零化子）。** 若非零 $\omega=v_1\wedge\cdots\wedge v_k$ 可分解，则
$$
W_\omega=\operatorname{span}(v_1,\ldots,v_k).
\tag{149.2}
$$

**证明。** 若 $v$ 是这些 $v_i$ 的线性组合，则 $v\wedge\omega$ 的每一项都重复某个因子，必为零，所以右侧包含于左侧。反过来，将线性无关组 $v_1,\ldots,v_k$ 扩充为 $V$ 的一组基 $v_1,\ldots,v_n$。写 $v=\sum_{j=1}^n a_jv_j$，则
$$
v\wedge\omega=\sum_{j=k+1}^na_j v_j\wedge v_1\wedge\cdots\wedge v_k.
$$
右端不同的 $j$ 对应不同的 $k+1$ 阶外幂基向量（相差至多一个符号），所以相互线性无关。若楔积为零，则所有 $a_j=0$ 对 $j>k$，即 $v$ 属于右侧。若 $k=n$，求和为空，结论同样成立，因为张成空间就是整个 $V$。$\square$

因此虽然可分解外向量的因子分解并不唯一，但因子所张成的子空间由 $\omega$ 唯一确定。将 $\omega$ 乘以非零标量不改变 $W_\omega$，这一性质用于下一章的子空间齐次坐标。

## 149.2 楔积零化子维数判据

**定理 149.2（一般外向量的可分解性）。** 对任意非零 $\omega\in\bigwedge^k V$，$1\le k\le n$，有 $\dim W_\omega\le k$，而且
$$
\omega\text{ 可分解}
\quad\Longleftrightarrow\quad
\dim W_\omega=k.
\tag{149.3}
$$
因此可分解性可以通过线性映射 $v\mapsto v\wedge\omega$ 的核维数判定。

**证明。** 设 $\dim W_\omega=d$，先在零化子中选取基 $e_1,\ldots,e_d$，再将其扩充为 $V$ 的一组基 $e_1,\ldots,e_n$。将 $\omega$ 写为第 $k$ 次外幂基的线性组合 $\sum_{|I|=k}c_Ie_I$，其中 $I$ 按递增顺序、$e_I$ 是相应外积。

固定任意 $1\le j\le d$。由 $e_j\in W_\omega$，$e_j\wedge\omega=0$。在展开中，含 $j\in I$ 的项均为零；对于 $j\notin I$，外积 $e_j\wedge e_I$ 是非零外幂基元素的一个带符号版本，且不同 $I$ 对应不同指标集 $\{j\}\cup I$，由基的线性无关性可知不会抵消。因此所有满足 $c_I\ne0$ 的指标集 $I$ 都必须包含 $j$。这对每个 $1\le j\le d$ 成立，所以非零项必须同时包含 $1,\ldots,d$。

因为 $\omega\ne0$，至少存在一个非零项，其指标集大小恰为 $k$，故 $d\le k$。若 $d=k$，唯一可能的非零系数对应 $I=\{1,\ldots,k\}$，所以 $\omega=c e_1\wedge\cdots\wedge e_k$ 且 $c\ne0$，故可分解（把系数放入任一因子）。反过来若可分解，由命题149.1 得 $\dim W_\omega=k$。$\square$

当 $k=1$ 时，非零向量本身可分解；当 $k=n$ 时，顶次外幂是一维空间，每个非零元素都可分解。该定理包含这两个边界情形。零外向量不在定理范围中，它的楔积零化子是整个 $V$。

## 149.3 二向量的标准形

考虑 $k=2$。任意二向量 $\omega$ 确定 $V^*$ 上的交替双线性形式
$$
B_\omega(f,g)=(f\wedge g)(\omega),
$$
其中对纯外积 $v\wedge w$，配对定义为 $(f\wedge g)(v\wedge w)=f(v)g(w)-f(w)g(v)$，再线性延拓。对偶基的坐标表明该对应是线性同构：交替形式的独立坐标正是 $\omega$ 在外幂基下的系数。

由交替双线性形式的标准形（第41章），存在 $V^*$ 的一组基使 $B_\omega$ 的矩阵由若干块 $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ 和一个零块组成。取该基的对偶基 $f_1,\ldots,f_n$（此处 $f_j\in V$），则 $\omega$ 可写为
$$
\omega=f_1\wedge f_2+f_3\wedge f_4+\cdots+
f_{2r-1}\wedge f_{2r},
\tag{149.4}
$$
其中 $2r=\operatorname{rank}B_\omega$。标准形中各非零二维块的系数均可规范为一，是因为相关数域为实数或复数，而交替型的非零二维块均可通过适当缩放获得上式。

**定理 149.3（二向量可分解性的等价判据）。** 对任意非零二向量 $\omega\in\bigwedge^2V$，以下条件等价：
1. $\omega$ 可分解；
2. $\operatorname{rank}B_\omega=2$；
3. $\omega\wedge\omega=0$。

**证明。** 若 $\omega=v\wedge w$ 非零，$v,w$ 独立；将其扩充为 $V$ 的一组基，在相应对偶基中，$B_\omega$ 的矩阵只有一个非零标准二维块，所以秩为二。反之按 (149.4)，若秩为二，则只有一项，故可分解。

由 (149.4) 展开平方外积。每个二维纯外积与自身的外积为零；不同的两项交换时符号为 $(-1)^{2\cdot2}=1$，所以
$$
\omega\wedge\omega=
2\sum_{1\le a<b\le r}
f_{2a-1}\wedge f_{2a}\wedge f_{2b-1}\wedge f_{2b}.
$$
若 $r=1$，该和为空，故为零。若 $r\ge2$，和中至少一项，且各项对应不同的四阶外幂基向量，它们线性无关；又因数域特征为零，系数二非零，因此平方外积非零。故条件2与3等价。$\square$

平方外积条件适用于二向量，不应直接用作任意次数下的可分解判据：例如对于奇数次数 $k$，总有 $\omega\wedge\omega=(-1)^{k^2}\omega\wedge\omega=-\omega\wedge\omega$，所以无论是否可分解，平方外积都为零。一般次数应使用定理149.2等一般可分解性判据。

## 149.4 二向量的 Plücker 二次关系

取基 $e_1,\ldots,e_n$，写 $\omega=\sum_{i<j}p_{ij}e_i\wedge e_j$。对任意四个递增指标 $i<j<h<\ell$，展开平方外积得到 $e_i\wedge e_j\wedge e_h\wedge e_\ell$ 的坐标为
$$
2(p_{ij}p_{h\ell}-p_{ih}p_{j\ell}+p_{i\ell}p_{jh}).
$$
符号分别来自对这四个指标的三种二组配对：第一种原顺序为正，第二种交换一次取负，第三种交换两次取正。每对二向量在乘积中按两种块次序各出现一次，故系数乘以二。

由定理149.3，只要 $\omega$ 非零，可分解性便等价于对每个四元递增指标都满足
$$
p_{ij}p_{h\ell}-p_{ih}p_{j\ell}+p_{i\ell}p_{jh}=0.
\tag{149.5}
$$
这是二向量情况下的 Plücker 二次关系。若 $n<4$，不存在这样的四元指标，平方外积自动为零，所以所有非零二向量均可分解；这与标准形最多含一个非零二维块的结论一致。

## 习题

<div data-mb-exercise="ch149-ex01">

**149.1** 在 $\mathbb R^3$ 中取 $\omega=e_1\wedge(e_2+e_3)$，直接计算一般向量 $(a,b,c)^{\mathsf T}$ 与 $\omega$ 的楔积，求 $W_\omega$ 及其维数。

</div>

<div data-mb-exercise="ch149-ex02">

**149.2** 在 $\mathbb R^4$ 中取 $\omega=e_1\wedge e_2+e_3\wedge e_4$。求 $\omega\wedge\omega$ 与 $W_\omega$，判断其是否可分解。

</div>

<div data-mb-exercise="ch149-ex03">

**149.3** 对 $\omega=e_1\wedge e_2+e_1\wedge e_3$，明确给出一个纯外积分解，求其对应交替双线性形式的秩，并验证平方外积为零。

</div>

<div data-mb-exercise="ch149-ex04">

**149.4** 在四维空间中，给定二向量系数 $p_{12}=1,p_{13}=2,p_{14}=0,p_{23}=0,p_{24}=3,p_{34}=t$。求唯一使该二向量可分解的实数 $t$，并显式构造这样的分解。

</div>

<div data-mb-exercise="ch149-ex05">

**149.5** 在六维空间中取三向量 $\omega=e_1\wedge e_2\wedge e_3+e_4\wedge e_5\wedge e_6$。证明 $\omega\wedge\omega=0$，但 $W_\omega=\{0\}$，从而说明平方外积判据不能推广到三次外幂。

</div>
