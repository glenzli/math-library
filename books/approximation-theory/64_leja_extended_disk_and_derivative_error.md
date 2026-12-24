# 第六十四章　Leja 插值的外部圆盘误差与导数恢复

前两章分别建立了解析函数的插值误差和节点数据扰动的放大估计。许多应用真正需要恢复的却是函数导数：同样的节点值噪声经过求导可能显著放大，尤其在不断增加插值次数时。本章先利用节点多项式的二进分块将解析误差估计扩展到略大的圆盘上，再通过 Cauchy 公式控制原圆盘内的任意固定阶导数。最后对数据扰动引入多项式导数界，给出按噪声水平选择节点数的充分条件。

## 64.1 外部圆上的双向乘积界

记 $D_r=\{z:|z|\le r\}$。第61章已知任意前缀的多项式具有因式分解

$$
w_n(z)=\prod_{k\in I}(z^{2^k}-\eta_k),\quad
n=\sum_{k\in I}2^k,\quad |\eta_k|=1.
$$

对固定 $r>1$ 及 $z\in D_r$，三角不等式得

$$
|w_n(z)|\le\prod_{k\in I}(r^{2^k}+1)
\le r^n\prod_{k=0}^\infty(1+r^{-2^k}).
$$

这里的无穷乘积还可显式求和。对 $0<u<1$，由逐次平方的差分解，

$$
(1-u)\prod_{k=0}^m(1+u^{2^k})=1-u^{2^{m+1}}.
$$

令 $m\to\infty$，得乘积为 $(1-u)^{-1}$。取 $u=1/r$，因此

$$
\|w_n\|_{D_r}\le \frac{r}{r-1}\,r^n.
$$

另一方面，对 $R>r$ 以及 $|\zeta|=R$，第61章的下界是 $|w_n(\zeta)|\ge C_R R^n$，其中 $C_R=\prod_{k=0}^\infty(1-R^{-2^k})>0$。前者控制略大圆盘上的节点多项式，后者控制围道积分分母；两者并不要求节点数正好为二的幂。

## 64.2 从函数近似到全部固定阶导数

设 $f$ 在闭半径 $R>1$ 圆盘的邻域全纯，记 $M_R=\max_{|\zeta|=R}|f(\zeta)|$，并用前 $n$ 个二进 Leja 点构造 $I_{n-1}f$。对任何 $1<r<R$，上一章之前的围道余项公式仍适用于 $z\in D_r$，因为节点和 $z$ 都处于围道 $|\zeta|=R$ 内部：

$$
f(z)-I_{n-1}f(z)=\frac1{2\pi i}
\int_{|\zeta|=R}\frac{f(\zeta)w_n(z)}{w_n(\zeta)(\zeta-z)}\,d\zeta.
$$

由 64.1 及 $|\zeta-z|\ge R-r$，

$$
\|f-I_{n-1}f\|_{D_r}\le
A(r,R)\left(\frac rR\right)^n,
\qquad
A(r,R)=\frac{R M_R r}{(R-r)(r-1)C_R}.
$$

对任何 $|z|\le1$，以 $z$ 为中心的半径 $r-1$ 小圆包含于 $D_r$。误差函数在 $D_r$ 附近全纯，用 Cauchy 高阶导数公式，得对非负整数 $j$

$$
\|f^{(j)}-(I_{n-1}f)^{(j)}\|_D
\le \frac{j!}{(r-1)^j}A(r,R)(r/R)^n.
$$

于是无论前缀长度为何，每个固定阶导数均在闭单位圆盘上按几何率收敛。这里要用的是略大圆盘的误差，而不是仅凭边界处的函数最大模误差就断言导数也小。对任意固定 $1<\tilde R<R$，取 $r=R/\tilde R$（仍在 $1<r<R$ 内）可将几何率写成 $\tilde R^{-n}$。

## 64.3 噪声多项式的导数放大

若已知带误差的节点值 $f(e_k)+\eta_k$，$|\eta_k|\le\varepsilon$，令 $\widehat I_{n-1}f$ 为对应插值多项式。它与精确插值的差 $P=\sum_{k<n}\eta_k\ell_k^{(n)}$ 是次数至多 $n-1$ 的多项式，且 $\|P\|_D\le\varepsilon\Lambda_n$。利用上一章的倒置多项式证明，对 $|z|\le1+1/n$ 有

$$
|P(z)|\le(1+1/n)^{n-1}\|P\|_D\le e\|P\|_D.
$$

围绕任意 $|z|\le1$ 取半径 $1/n$ 的小圆，用 Cauchy 高阶导数公式，

$$
\|P^{(j)}\|_D\le e j! n^j\|P\|_D
\le e j! n^j\varepsilon\Lambda_n.
$$

这比反复应用一阶导数界的常数简单（只出现一个 $e$，而不是每一阶重复乘 $e$）。虽然当 $j\ge n$ 时多项式导数其实为零，给出的上界仍成立。于是完整误差满足

$$
\|f^{(j)}-(\widehat I_{n-1}f)^{(j)}\|_D
\le \frac{j! A(r,R)}{(r-1)^j}(r/R)^n
+e j! n^j\varepsilon\Lambda_n.
$$

前项随 $n$ 几何下降，后项在最坏情形随 $n$ 增长。对完整二进块，已有 $\Lambda_n\le3+\log n$；对任意前缀，则可用第63章的 $n(4e+2+2\log(2n))$。因此只要数据噪声不为零，就不能仅从精确插值误差的下降推断任意增加次数都有益。

## 64.4 根据噪声水平选择截尾次数

固定 $1<r<R$、导数阶数 $j$，令 $q=r/R\in(0,1)$。考虑 $\varepsilon\in(0,e^{-1})$，并取

$$
n=\left\lceil\frac{\log(1/\varepsilon)}{\log(1/q)}\right\rceil.
$$

则 $q^n\le\varepsilon$，且 $n=O(\log(1/\varepsilon))$（常数可依赖 $q$）。使用任意前缀的稳定性界，误差为

$$
O\left(\varepsilon[\log(1/\varepsilon)]^{j+1}
(1+\log\log(1/\varepsilon))\right),
$$

当 $\varepsilon\downarrow0$ 时趋于零。若选用不小于该整数的最小二的幂 $M$，它满足 $n\le M<2n$，几何项不会增加，同时完整块的 Lebesgue 常数更小，故得到改进的上界

$$
O\left(\varepsilon[\log(1/\varepsilon)]^j
(1+\log\log(1/\varepsilon))\right).
$$

这些是充分的误差保证，并不是关于最佳截尾的必要条件或精确最优阶。实际选取可根据采样预算和完整块是否可用调整；这里说明噪声逐渐变小时，适度增加而非无限增加插值次数，可以保证固定阶导数的可靠恢复。

## 64.5 习题

<div data-mb-exercise="ch64-ex01">

证明有限乘积恒等式 $(1-u)\prod_{k=0}^m(1+u^{2^k})=1-u^{2^{m+1}}$，再由其推导 $\|w_n\|_{D_r}\le r^{n+1}/(r-1)$。

</div>

<div data-mb-exercise="ch64-ex02">

重做扩展圆盘上的围道余项估计，证明半径 $r$ 的几何误差，并据此控制单位圆盘上的固定 $j$ 阶导数。

</div>

<div data-mb-exercise="ch64-ex03">

对次数不超过 $n-1$ 的多项式扰动 $P$，证明 $\|P^{(j)}\|_D\le e j!n^j\|P\|_D$，将其转化为带噪节点数据的导数误差估计。

</div>

<div data-mb-exercise="ch64-ex04">

取 $R=2$、$r=3/2$、$M_2\le1$。利用 $C_2\ge 1/6$（可由第61章的乘积界验证），求单位圆盘上二阶导数的具体精确插值误差上界；当 $n=8$ 时给出同时含噪声 $\varepsilon$ 的上界。

</div>

<div data-mb-exercise="ch64-ex05">

对固定 $j$、$q\in(0,1)$，严格核对 64.4 里由噪声水平选取前缀长度及改为完整二进块时的两个误差阶。解释它们为何不等同于最优下界。

</div>

[本章习题解答](SOLUTIONS.md#第六十四章)
