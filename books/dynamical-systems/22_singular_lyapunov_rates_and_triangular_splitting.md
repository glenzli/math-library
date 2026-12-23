# 第二十二章　除了最快的伸长，还有哪些方向的增长能够读出来

上一章只追踪乘积矩阵能把一根线拉长多少。若要知道第二个、第三个伸长尺度，可以量一个小平行多面体的体积：最大的两个尺度恰好一起进入最大面积伸长率。另一方面，伸长率的极限并不直接告诉我们方向是否能沿轨道对齐。二维三角例子会让这两道题分开：先有尺度，再用一条可收敛的级数找到慢直线。

## 22.1　外幂把多个奇异值的乘积变成一个范数

沿用[上一章](21_bounded_matrix_cocycles_and_top_lyapunov_exponent.md)的 $A,T,\mu$ 和均匀可逆界。对任意矩阵 $M$，记奇异值从大到小为 $\sigma_1(M),\ldots,\sigma_d(M)$。$\wedge^k M$ 作用于 $\wedge^k\mathbb R^d$，将 $v_1\wedge\cdots\wedge v_k$ 送到 $Mv_1\wedge\cdots\wedge Mv_k$；楔积空间的内积取标准基楔积为规范正交基。

**定理 22.1（奇异值增长率）。** 存在常数 $\lambda_1\ge\cdots\ge\lambda_d$，使几乎处处同时对每个 $k$ 有
$$
\lambda_k=\lim_{n\to\infty}\frac1n\log \sigma_k(A^{(n)}(x)).
\tag{22.1}
$$
令 $\Lambda_0=0$，$\Lambda_k$ 为余循环 $\wedge^k A$ 的最高指数，则 $\lambda_k=\Lambda_k-\Lambda_{k-1}$，特别是
$$
\sum_{k=1}^d\lambda_k=\int_X\log|\det A(x)|\,d\mu(x).
\tag{22.2}
$$

**证明。** 若 $M=U\Sigma V^*$ 为奇异值分解，$\wedge^k U,\wedge^k V$ 都保持楔积内积；$\wedge^k\Sigma$ 在标准楔积基上对角，其对角元为选取的 $k$ 个奇异值的乘积。所以
$$
\|\wedge^k M\|=\sigma_1(M)\cdots\sigma_k(M).
$$
外幂与矩阵乘积交换，故 $\wedge^k A$ 仍为余循环，范数与逆范数均有上界 $K^k$。对 $k=1,\ldots,d$ 应用上一章定理并取有限个全测度集合的交，得到前 $k$ 个对数奇异值之和除以 $n$ 的极限 $\Lambda_k$。相邻相减给 (22.1)；排列关系逐步成立，取极限仍保留。$k=d$ 时，乘积等于 $|\det A^{(n)}(x)|$；取对数成为沿轨道的加性和，再由 Birkhoff 平均，得 (22.2)。这里只得到了每步最优奇异尺度的增长率；一般方向的可测不变分解没有由此证明。

## 22.2　一条慢方向可以靠未来的剪切逐项修正

设 $d=2$，且在已有坐标中
$$
A(x)=\begin{pmatrix}a(x)&b(x)\\0&d_0(x)\end{pmatrix},\qquad
\left|\frac{d_0(x)}{a(x)}\right|\le q<1
\tag{22.3}
$$
几乎处处。各矩阵和逆矩阵有统一界，所以对角元远离零，$b/a$ 有界。横向直线已由三角形结构保持；如果把慢直线写为 $\mathbb R(h(x),1)$，不变条件要求
$$
a(x)h(x)+b(x)=d_0(x)h(Tx).
\tag{22.4}
$$
右侧出现的是下一步的慢方向，而不是当前矩阵单独的慢特征向量。

**定理 22.2（显式支配分裂）。** 写 $r(x)=d_0(x)/a(x)$、$c(x)=b(x)/a(x)$，则 (22.4) 在有界可测 $h$ 中有唯一解（按几乎处处相等），由
$$
h(x)=-\sum_{j\ge0}\left[\prod_{\ell=0}^{j-1}r(T^\ell x)\right]c(T^jx)
\tag{22.5}
$$
给出，空积取一。横向 $\mathbb R(1,0)$ 和慢直线 $\mathbb R(h(x),1)$ 形成夹角离零有统一下界的不变直线对。各自的增长率分别为
$$
\lambda_{\rm fast}=\int\log|a|\,d\mu,\qquad
\lambda_{\rm slow}=\int\log|d_0|\,d\mu,\qquad
\lambda_{\rm slow}-\lambda_{\rm fast}\le\log q<0.
\tag{22.6}
$$
它们就是 $\lambda_1,\lambda_2$。任何不沿慢直线的非零向量，在几乎每个基点上都具有快增长率。

**证明。** 删去坏集合的所有前像，便可沿每条剩余轨道使用共同界。级数第 $j$ 项的绝对值至多 $q^j\|c\|_\infty$，因此一致收敛，且 $\|h\|_\infty\le\|c\|_\infty/(1-q)$。剥去首项后恰得 $h=r\,h\circ T-c$，即 (22.4)。两个有界解的差 $H$ 满足 $H(x)=r(x)H(Tx)$，迭代 $n$ 次得 $|H(x)|\le q^n\|H\|_\infty$，所以两者相同。由于第二条线可用 $(h,1)$ 作方向，$h$ 的有界性即保证夹角离零。

令 $C(x)=\begin{pmatrix}1&h(x)\\0&1\end{pmatrix}$，则 $C,C^{-1}$ 都统一有界，(22.4) 正是
$$
A(x)C(x)=C(Tx)\operatorname{diag}(a(x),d_0(x)).
$$
沿轨道相乘，把 $A^{(n)}(x)$ 化为
$$
C(T^n x)\operatorname{diag}\left(\prod_{j<n}a(T^jx),\prod_{j<n}d_0(T^jx)\right)C(x)^{-1}.
$$
中间两个乘积的绝对值比（慢比快）至多 $q^n$。两侧基变换有界且逆有界，不改乘积范数的指数；因此最高指数就是快对角项的增长率。Birkhoff 给两对角项的各自平均，行列式给第二奇异指数；并由 $\log|d_0/a|\le\log q$ 得 (22.6)。同样，将一个固定向量在 $C(x)$ 的基中展开：若快坐标非零，非零的快项给增长率下界，慢项的比又指数下降，故增长率为快指数；若仅有慢坐标则为慢指数。这里用了三角形给出的统一支配条件，不应把这项结论推广到只知道 (22.1) 的一般情形。

## 习题

<div data-mb-exercise="ch22-ex01">

**习题 22.1。** 若 $|\det A(x)|=1$ 几乎处处，证明 $\sum_k\lambda_k=0$。对常矩阵 $A=\begin{pmatrix}0&2\\1/2&0\end{pmatrix}$，计算两个指数，并与这个单步矩阵的奇异值比较。

</div>

<div data-mb-exercise="ch22-ex02">

**习题 22.2。** 对常三角矩阵 $A=\begin{pmatrix}3&2\\0&1\end{pmatrix}$，用 (22.5) 求慢直线，核对它与相应特征向量一致，并给出两条线上的增长率。

</div>

<div data-mb-exercise="ch22-ex03">

**习题 22.3。** 两点交换系统中令 $a=2,d_0=1$ 恒定，$b$ 在两点分别为 $1,-1$。分别求两点处的 $h$，说明慢线可以随轨道移动，即使两对角元不变。

</div>

<div data-mb-exercise="ch22-ex04">

**习题 22.4。** 设 $C(x)$ 和其逆一致有界，令 $B(x)=C(Tx)A(x)C(x)^{-1}$。证明 $B$ 与 $A$ 的全部奇异增长指数一致。说明为何只验证最高指数不够。

</div>

<div data-mb-exercise="ch22-ex05">

**习题 22.5。** 将 (22.5) 截断到 $j=N-1$ 得 $h_N$。求 $\|h-h_N\|_\infty$ 的明确上界，并逐项计算 $h_N(x)-r(x)h_N(Tx)+c(x)$。说明这两种量分别检验什么。

</div>

[本章习题解答](SOLUTIONS.md#第二十二章)
