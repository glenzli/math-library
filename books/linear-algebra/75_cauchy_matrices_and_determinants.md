# 第七十五章　Cauchy 矩阵与行列式

前面利用 Vandermonde 矩阵讨论了给定节点上的多项式取值。若基函数改成具有指定极点的倒数函数，取值矩阵就有另一种特殊形式。一旦理解它仍可由多项式评价构成，就可以不做一般消元而直接计算行列式，并能给出任意数据的插值解。这种结构将揭示一类矩阵的全部方阵子式何时非零，而且能具体解释求解过程中的哪些分母来自节点间距、哪些来自极点间距。

## 75.1 评价矩阵的分解

以下令数域 $\mathbb F=\mathbb R$ 或 $\mathbb C$，令 $n\ge1$，$x_1,\ldots,x_n$ 两两不同，$y_1,\ldots,y_n$ 两两不同，且 $x_i\ne y_j$ 对全部 $1\le i,j\le n$ 成立。定义 Cauchy 矩阵
$$
C_{ij}=\frac1{x_i-y_j}.
$$
这里采用差号约定；若采用 $1/(x_i+z_j)$ 的定义，只需令 $y_j=-z_j$，但相应积公式的符号必须跟着变化。

令
$$
Q(t)=\prod_{j=1}^n(t-y_j),\qquad
R_j(t)=\frac{Q(t)}{t-y_j}=\prod_{k\ne j}(t-y_k).
$$
因为 $R_j$ 次数为 $n-1$，在单项式基中有系数矩阵 $B$：
$$
R_j(t)=\sum_{k=0}^{n-1}B_{k+1,j}t^k.
$$
写 $V_x=(x_i^{k-1})_{1\le i,k\le n}$ 为 Vandermonde 矩阵，令 $D_x=\operatorname{diag}(Q(x_1),\ldots,Q(x_n))$。由逐元素计算得到
$$
C=D_x^{-1}V_xB.
\tag{75.1}
$$
在 $y_i$ 处评价 $R_j$ 得 $R_j(y_i)=0$ 若 $i\ne j$；而 $R_j(y_j)=Q'(y_j)\ne0$。故
$$
V_yB=\operatorname{diag}(Q'(y_1),\ldots,Q'(y_n)).
\tag{75.2}
$$
由 $x_i$、$y_j$ 各自互异，$V_x,V_y$ 都可逆；$D_x$ 与 (75.2) 右侧也都可逆。这已经证明 Cauchy 矩阵可逆，而不需要计算行列式的显式值。

## 75.2 行列式的积公式

**定理 75.1（Cauchy 行列式）。** 在上述条件下，
$$
\det C=
\frac{\displaystyle\prod_{1\le i<k\le n}(x_k-x_i)
\prod_{1\le j<\ell\le n}(y_j-y_\ell)}
{\displaystyle\prod_{i=1}^n\prod_{j=1}^n(x_i-y_j)}.
\tag{75.3}
$$

**证明。** 由 (75.2) 和 Vandermonde 行列式公式，
$$
\det B=
\frac{\prod_{j=1}^n Q'(y_j)}
{\prod_{1\le j<\ell\le n}(y_\ell-y_j)}.
$$
分子中 $Q'(y_j)=\prod_{k\ne j}(y_j-y_k)$。每对 $j<\ell$ 在总积中恰出现两个因子 $(y_j-y_\ell)$ 和 $(y_\ell-y_j)$，因此
$$
\det B=\prod_{j<\ell}(y_j-y_\ell).
$$
再由 (75.1) 取行列式，$\det V_x=\prod_{i<k}(x_k-x_i)$，$\det D_x=\prod_{i,j}(x_i-y_j)$，代入立得 (75.3)。$n=1$ 时空积为 $1$，同样成立。$\square$

常见的和号约定 $A_{ij}=1/(x_i+z_j)$，其中 $x_i$、$z_j$ 各自互异且所有和非零，对应公式是
$$
\det A=
\frac{\prod_{i<k}(x_k-x_i)\prod_{j<\ell}(z_\ell-z_j)}
{\prod_{i,j}(x_i+z_j)}.
\tag{75.4}
$$
若两组实数严格递增，并且每个 $x_i+z_j>0$，上述行列式严格为正。

这个积公式也适用于矩形 Cauchy 矩阵的任意方阵子矩阵。若有 $m$ 个互异节点、$n$ 个互异极点，仍要求所有节点不同于所有极点，那么任取 $k$ 个不同行和 $k$ 个不同列（$1\le k\le\min(m,n)$），所得子矩阵满足同一公式，故其行列式非零。因此矩形 Cauchy 矩阵的秩恰为 $\min(m,n)$。若节点或极点不再互异，相同行或列就可能使这一结论失效。

## 75.3 从给定取值反求系数

求解 $Cc=b$ 等价于寻找有理函数
$$
f(t)=\sum_{j=1}^n\frac{c_j}{t-y_j},
\qquad f(x_i)=b_i \quad(1\le i\le n).
$$
其公共分子 $P(t)=Q(t)f(t)=\sum_j c_j R_j(t)$ 次数低于 $n$。所以问题等价于在互异节点上指定
$$
P(x_i)=Q(x_i)b_i.
$$
由 Lagrange 插值唯一构造
$$
P(t)=\sum_{i=1}^n Q(x_i)b_i L_i(t),\qquad
L_i(t)=\prod_{k\ne i}\frac{t-x_k}{x_i-x_k}.
\tag{75.5}
$$
在 $y_j$ 处利用 $P(y_j)=c_jQ'(y_j)$，得到系数
$$
c_j=\frac{P(y_j)}{Q'(y_j)}
=\sum_{i=1}^n\frac{Q(x_i)L_i(y_j)}{Q'(y_j)}b_i.
\tag{75.6}
$$
于是逆矩阵第 $j$ 行第 $i$ 列恰为 $Q(x_i)L_i(y_j)/Q'(y_j)$。节点与极点各自不同保证这些表达式有定义。

例如取 $(x_1,x_2)=(2,3)$、$(y_1,y_2)=(0,1)$：
$$
C=\begin{pmatrix}1/2&1\\1/3&1/2\end{pmatrix},
\qquad \det C=-1/12.
$$
给定数据 $b=(5/2,4/3)^\top$，$Q=t(t-1)$，故 $P(2)=5,P(3)=8$；唯一一次及以下多项式为 $P(t)=3t-1$。由 $Q'(0)=-1,Q'(1)=1$ 得 $c_1=1,c_2=2$。代回 $f(t)=1/t+2/(t-1)$，直接验证两个取值。这种求解不需要先计算通用的矩阵逆。

## 习题

<div data-mb-exercise="ch75-ex01">

**75.1** 取节点 $2,3$ 和极点 $0,1$，用差号积公式求 Cauchy 行列式，再通过 (75.6) 求逆矩阵，最后用直接乘法核对。

</div>

<div data-mb-exercise="ch75-ex02">

**75.2** 对节点 $2,3$ 和极点 $0,1$，给定有理函数的取值 $5/2,4/3$。用分子插值和在极点处评价的方法求其倒数基系数，并验证取值。

</div>

<div data-mb-exercise="ch75-ex03">

**75.3** 用和号约定，取 $x_1=1,x_2=2,z_1=1,z_2=3$。计算二阶行列式，说明其正号如何从各因子的符号直接看出，再用普通二阶行列式核对数值。

</div>

<div data-mb-exercise="ch75-ex04">

**75.4** 构造节点为 $2,3,4$、极点为 $0,1$ 的三行两列 Cauchy 矩阵，计算前两行与后两行分别形成的二阶子式，并确定矩阵的秩。

</div>

<div data-mb-exercise="ch75-ex05">

**75.5** 若 $n=2$、节点都等于 $2$、极点仍为 $0,1$，写出矩阵及其秩。求方程 $Cc=(1,1)^\top$ 的所有解，并判断 $Cc=(1,2)^\top$ 是否有解。

</div>
