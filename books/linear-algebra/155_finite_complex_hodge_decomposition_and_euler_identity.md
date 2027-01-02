# 第一百五十五章　有限维余链复形的 Hodge 分解与 Euler–Poincaré 恒等式

上一章的 Koszul 复形在每个次数正合，即各映射的核等于前一步的像。然而一般有限维复形未必正合。核与前一步像之商刻画不正合部分；若各空间具有内积，可构造与前一步像正交的代表，并得到三个正交子空间之直和。本章建立有限维余链复形的 Hodge 分解和维数恒等式，这些结论只使用基本线性代数，不涉及额外的分析条件。

## 155.1 余链复形与上同调空间

设 $C^0,\ldots,C^m$（$m\ge0$）是同一数域 $\mathbb R$ 或 $\mathbb C$ 上的有限维向量空间，并给定线性映射
$$
D_i:C^i\longrightarrow C^{i+1}\qquad(0\le i<m)
$$
满足 $D_{i+1}D_i=0$（$0\le i<m-1$；当 $m\le1$ 时没有这样的内部指标）。约定 $C^{-1}=C^{m+1}=0$、$D_{-1}=0,D_m=0$，故端点可统一处理。这种序列称为有限余链复形。

令 $Z^i=\ker D_i$、$B^i=\operatorname{im}D_{i-1}$。复形条件保证 $B^i\subseteq Z^i$，分别称它们为第 $i$ 次闭余链空间与正合余链空间（下文亦称恰当向量空间）。相应的商
$$
H^i=Z^i/B^i
$$
称为第 $i$ 次上同调空间。其含义是：两个闭余链之差若属于前一步的像，则确定同一个上同调类。复形在 $i$ 次正合，恰等价于 $H^i=0$。

若令 $b_i=\dim H^i$，$c_i=\dim C^i$，$r_i=\operatorname{rank}D_i$，由秩—零化度定理和商空间维数公式，
$$
b_i=\dim\ker D_i-\dim\operatorname{im}D_{i-1}
=c_i-r_i-r_{i-1}.
\tag{155.1}
$$
其中 $r_{-1}=r_m=0$。因此无须显式取商空间的基，即可由相邻两个线性映射的秩计算其维数。

## 155.2 有限维 Hodge Laplacian 与正交分解

给每个 $C^i$ 配备一个正定内积（实数域上的对称双线性内积或复数域上的 Hermitian 内积），$D_i^*:C^{i+1}\to C^i$ 表示对应伴随。定义第 $i$ 次 Hodge Laplacian
$$
\Delta_i=D_{i-1}D_{i-1}^*+D_i^*D_i:C^i\to C^i.
\tag{155.2}
$$
它自伴，而且对于任意 $x\in C^i$，
$$
\langle \Delta_i x,x\rangle
=\|D_{i-1}^*x\|^2+\|D_i x\|^2\ge0.
$$
称 $\mathcal H^i=\ker\Delta_i$ 为调和空间。由上式，
$$
\mathcal H^i=\ker D_i\cap\ker D_{i-1}^*.
\tag{155.3}
$$
若 $\Delta_ix=0$ 则两个范数均为零；反过来若两映射均作用为零，由 (155.2) 直接得 $\Delta_ix=0$。

**定理 155.1（有限维 Hodge 分解）。** 对每个 $0\le i\le m$，有正交直和
$$
C^i=
\operatorname{im}D_{i-1}
\ \mathbin{\perp\!\oplus}\
\mathcal H^i
\ \mathbin{\perp\!\oplus}\
\operatorname{im}D_i^*.
\tag{155.4}
$$
并且映射 $h\mapsto h+B^i$ 给出 $\mathcal H^i$ 到 $H^i$ 的线性同构。

**证明。** 由 $D_iD_{i-1}=0$，对任意 $\xi\in C^{i-1},\eta\in C^{i+1}$，
$$
\langle D_{i-1}\xi,D_i^*\eta\rangle
=\langle D_iD_{i-1}\xi,\eta\rangle=0.
$$
所以两个像空间相互正交。又 $\ker D_{i-1}^*=(\operatorname{im}D_{i-1})^\perp$、$\ker D_i=(\operatorname{im}D_i^*)^\perp$，结合 (155.3)，$\mathcal H^i$ 恰是这两个像空间之和的正交补。有限维内积空间为任一子空间及其正交补的直和，于是得到 (155.4)。

若 $x$ 是闭向量，则 $x\in\ker D_i=(\operatorname{im}D_i^*)^\perp$，故其第三个正交分量为零。于是
$$
Z^i=B^i\ \mathbin{\perp\!\oplus}\ \mathcal H^i.
$$
因此每个上同调类包含唯一的调和向量 $h$：取闭余链在该正交分解中的调和分量即可。唯一性来自两个子空间的交为零空间。因此 $h\mapsto h+B^i$ 是线性双射。$\square$

因此上同调类可以由原内积空间中的调和向量唯一表示。调和代表依赖于所选内积，但调和空间的维数不依赖，因为它等于只由复形决定的 $b_i$。特别地，复形在第 $i$ 次正合，当且仅当 $\mathcal H^i=0$，等价于 $\Delta_i$ 可逆（零维空间上的唯一自映射也为可逆映射）。

## 155.3 Euler–Poincaré 恒等式

**定理 155.2（Euler–Poincaré 恒等式）。** 对任意有限余链复形，
$$
\sum_{i=0}^m(-1)^i\dim C^i
=\sum_{i=0}^m(-1)^i\dim H^i.
\tag{155.5}
$$

**证明。** 由 (155.1)，对每个次数有 $c_i=b_i+r_i+r_{i-1}$。计算交替和：
$$
\sum_{i=0}^m(-1)^i c_i
=\sum_{i=0}^m(-1)^i b_i+
\sum_{i=0}^m(-1)^i r_i+
\sum_{i=0}^m(-1)^i r_{i-1}.
$$
对末项作换指标，由 $r_{-1}=r_m=0$，
$$
\sum_{i=0}^m(-1)^i r_{i-1}
=-\sum_{j=0}^{m-1}(-1)^j r_j
=-\sum_{j=0}^{m}(-1)^j r_j.
$$
所以两个秩交替和相消，得到所述等式。$\square$

它说明尽管复形中各映射的秩可以变化，但在余链空间的维数已知时，上同调维数的交替和已经确定。例如若所有次数都正合，则必须有 $\sum_i(-1)^ic_i=0$。逆命题一般不成立：交替和为零只表示偶次和奇次维数总和相等，不保证每个单独次数的上同调空间为零。

## 155.4 三空间复形的 Hodge 分解实例

考虑复形
$$
\mathbb R\xrightarrow{D_0}\mathbb R^3
\xrightarrow{D_1}\mathbb R
$$
其中
$$
D_0=\begin{pmatrix}1\\1\\0\end{pmatrix},
\qquad D_1=\begin{pmatrix}1&-1&0\end{pmatrix}.
$$
因为 $D_1D_0=0$，这是一个余链复形。两映射秩都为一，因此由 (155.1)，上同调维数为 $b_0=0,b_1=1,b_2=0$。中间次数的三个分量分别是
$$
\operatorname{im}D_0=\mathbb R(1,1,0)^{\mathsf T},\quad
\mathcal H^1=\mathbb R(0,0,1)^{\mathsf T},\quad
\operatorname{im}D_1^*=\mathbb R(1,-1,0)^{\mathsf T}.
$$
它们彼此正交并张成 $\mathbb R^3$。计算得
$$
\Delta_1=D_0D_0^{\mathsf T}+D_1^{\mathsf T}D_1
=\operatorname{diag}(2,2,0),
$$
其核为调和空间。该例中整个余链空间维数的交替和为 $1-3+1=-1$，上同调维数的交替和为 $0-1+0=-1$，与 (155.5) 一致。

## 习题

<div data-mb-exercise="ch155-ex01">

**155.1** 考虑三个空间的维数依次为 $(2,5,3)$，且两个映射秩依次为 $(2,2)$，组成余链复形。求各次数上同调维数并验证 Euler–Poincaré 恒等式。

</div>

<div data-mb-exercise="ch155-ex02">

**155.2** 沿用第155.4节的三空间复形，分别求 $\Delta_0,\Delta_1,\Delta_2$ 以及各次数调和空间，核对上同调维数。

</div>

<div data-mb-exercise="ch155-ex03">

**155.3** 设一个有限余链复形的每个次数上同调均为零。证明所有 Laplacian 均可逆（含零维约定），并证明各余链空间维数的交替和为零。

</div>

<div data-mb-exercise="ch155-ex04">

**155.4** 举出一个余链空间维数交替和为零但并非正合的有限余链复形，直接求其上同调维数并解释为何不违反 (155.5)。

</div>

<div data-mb-exercise="ch155-ex05">

**155.5** 在第155.4节的中间空间中，给定闭向量 $x=(2,2,3)^{\mathsf T}$。确定其恰当分量和调和分量，说明为什么调和分量是此上同调类中唯一的调和代表。

</div>
