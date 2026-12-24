# 第一百五十五章　有限复形的 Hodge 分解与 Euler 维数恒等式

上一章的 Koszul 复形是一个具体例子，在每个次数上的核恰由前一步的像填满。然而对于任意一列满足连续两次映射为零的有限维线性映射，这种正合性未必成立。核与前一步像之间剩余的方向可以通过商空间来描述；如果各空间带有内积，还可以直接在原空间中挑选与像正交的代表向量，并将整个空间分成三个相互正交的部分。本章建立有限维余链复形的 Hodge 分解和维数恒等式，这些结论只使用基本线性代数，不需要额外的几何分析假设。

## 155.1 余链复形与商空间

设有有限个实或复向量空间 $C^0,\ldots,C^m$，其中 $m\ge0$，以及线性映射
$$
D_i:C^i\longrightarrow C^{i+1}\qquad(0\le i<m)
$$
满足 $D_{i+1}D_i=0$。约定 $C^{-1}=C^{m+1}=0$、$D_{-1}=0,D_m=0$，于是端点也可使用统一记号。这种序列称为有限余链复形。

令 $Z^i=\ker D_i$、$B^i=\operatorname{im}D_{i-1}$。复形条件保证 $B^i\subseteq Z^i$，分别称它们为第 $i$ 次闭向量空间与恰当向量空间。相应的商
$$
H^i=Z^i/B^i
$$
称为第 $i$ 次上同调空间。其含义是：两个闭向量如果差属于前一步的像，就表示同一个等价类。复形在 $i$ 次正合，恰等价于 $H^i=0$。

若令 $b_i=\dim H^i$，$c_i=\dim C^i$，$r_i=\operatorname{rank}D_i$，由秩—零化度定理和商空间维数公式，
$$
b_i=\dim\ker D_i-\dim\operatorname{im}D_{i-1}
=c_i-r_i-r_{i-1}.
\tag{155.1}
$$
其中 $r_{-1}=r_m=0$。因此即使不显式构造商空间的基，也可由相邻两个线性映射的秩计算其维数。

## 155.2 有限维 Laplacian 与三个正交分量

给每个 $C^i$ 配备一个正定内积，$D_i^*:C^{i+1}\to C^i$ 表示对应伴随。定义第 $i$ 次 Hodge Laplacian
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
确实若 $\Delta_ix=0$ 则两个范数均为零；反过来若两映射均作用为零，由 (155.2) 直接得 $\Delta_ix=0$。

**定理155.1（有限维 Hodge 分解）。** 对每个 $0\le i\le m$，有正交直和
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
所以两个像空间互相正交。又 $\ker D_{i-1}^*=(\operatorname{im}D_{i-1})^\perp$、$\ker D_i=(\operatorname{im}D_i^*)^\perp$，结合 (155.3)，$\mathcal H^i$ 恰是这两个像空间之和的正交补。有限维内积空间中任一子空间与其正交补组成整个空间，于是得到 (155.4)。

若 $x$ 是闭向量，则 $x\in\ker D_i=(\operatorname{im}D_i^*)^\perp$，故它的第三个正交分量为零。于是
$$
Z^i=B^i\ \mathbin{\perp\!\oplus}\ \mathcal H^i.
$$
因此每个商空间等价类都包含唯一的调和向量 $h$：将代表向量分成恰当分量与调和分量即可得到。唯一性来自两个子空间交为零。因此 $h\mapsto h+B^i$ 既是线性的、又是双射。$\square$

这表明同调类可以由原内积空间中的实际向量表示，而无需始终在商空间符号中计算。调和代表依赖于所选内积，但调和空间的维数不依赖，因为它等于只由复形决定的 $b_i$。特别地，复形在第 $i$ 次正合，当且仅当 $\mathcal H^i=0$，等价于 $\Delta_i$ 可逆（空间为零时仍按通常零维含义理解）。

## 155.3 交替维数和

**定理155.2（Euler–Poincaré 恒等式）。** 对任意有限余链复形，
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
将末项换索引，由 $r_{-1}=r_m=0$，
$$
\sum_{i=0}^m(-1)^i r_{i-1}
=-\sum_{j=0}^{m-1}(-1)^j r_j
=-\sum_{j=0}^{m}(-1)^j r_j.
$$
所以两个秩交替和恰好抵消，得到所述等式。$\square$

它说明尽管复形中各映射的秩可以变化，但在链空间的维数已知时，上同调维数的交替和已经确定。例如若所有次数都正合，则必须有 $\sum_i(-1)^ic_i=0$。反方向一般不成立：交替和为零只要求总量抵消，不保证每个单独次数的上同调空间为零。

## 155.4 一个三空间的具体分解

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
它们彼此正交并张成 $\mathbb R^3$。直接计算
$$
\Delta_1=D_0D_0^{\mathsf T}+D_1^{\mathsf T}D_1
=\operatorname{diag}(2,2,0),
$$
其核恰为调和空间。该例中整个链空间维数的交替和为 $1-3+1=-1$，上同调维数的交替和为 $0-1+0=-1$，与 (155.5) 一致。

## 习题

<div data-mb-exercise="ch155-ex01">

**155.1** 考虑三个空间的维数依次为 $(2,5,3)$，且两个映射秩依次为 $(2,2)$，组成余链复形。求各次数上同调维数并验证 Euler–Poincaré 恒等式。

</div>

<div data-mb-exercise="ch155-ex02">

**155.2** 沿用第155.4节的三空间复形，分别求 $\Delta_0,\Delta_1,\Delta_2$ 以及各次数调和空间，核对上同调维数。

</div>

<div data-mb-exercise="ch155-ex03">

**155.3** 设一个有限余链复形的每个次数上同调均为零。证明所有 Laplacian 均可逆（含零维约定），并证明各链空间维数的交替和为零。

</div>

<div data-mb-exercise="ch155-ex04">

**155.4** 举出一个链空间维数交替和为零但并非正合的有限余链复形，直接求其上同调维数并解释为何不违反 (155.5)。

</div>

<div data-mb-exercise="ch155-ex05">

**155.5** 在第155.4节的中间空间中，给定闭向量 $x=(2,2,3)^{\mathsf T}$。确定其恰当分量和调和分量，说明为什么调和分量是此上同调类中唯一的调和代表。

</div>
