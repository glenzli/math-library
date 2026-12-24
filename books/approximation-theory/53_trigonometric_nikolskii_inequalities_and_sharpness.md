# 第五十三章　三角多项式的 Nikol'skii 范数不等式与锐性

如果一个周期函数只含有限多个频率，那么它的平均误差和最大误差之间究竟能差多少？对任意函数没有这种统一控制，因为一个很窄的尖峰可以逃过积分范数。限制最高频率后，峰值就不得不占据一段有确定长度的圆弧。这让我们得到带显式次数因子的范数比较，并且可以构造逼近这一量级的函数。

## 53.1 在概率测度下比较不同范数

记圆周为 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$，取归一化测度 $d\mu=dt/(2\pi)$。考虑次数至多 $n\ge1$ 的复三角多项式

$$
T(t)=\sum_{k=-n}^n c_k e^{ikt}.
$$

记 $\|T\|_p=(\int_{\mathbb T}|T|^p\,d\mu)^{1/p}$，$1\le p<\infty$；$\|T\|_\infty$ 为最大绝对值。Hölder 不等式给出 $\|T\|_p\le\|T\|_q$ 对 $p\le q$ 成立。现在需要反方向的界，其次数因子不可能完全消失。

由 [第七章](07_bernstein_and_markov_derivative_bounds.md) 对实三角多项式的 Bernstein 导数界，复系数情形也有 $\|T'\|_\infty\le n\|T\|_\infty$。事实上，固定一点 $t$，若 $T'(t)\ne0$，选取模为一的 $\lambda$ 使 $\lambda T'(t)$ 为非负实数；对实三角多项式 $\operatorname{Re}(\lambda T)$ 应用导数估计即可。若导数为零则无需旋转。

## 53.2 峰值附近必有一段大值区间

设 $M=\|T\|_\infty>0$ 且 $|T(t_0)|=M$。由导数界，当圆周距离 $d(t,t_0)\le1/(2n)$ 时，

$$
|T(t)|\ge M-|T(t)-T(t_0)|\ge M/2.
$$

这段圆弧的 $\mu$ 测度为 $1/(2\pi n)$。因而

$$
\|T\|_p^p\ge\frac{(M/2)^p}{2\pi n},\qquad
\|T\|_\infty\le 2(2\pi n)^{1/p}\|T\|_p.
$$

若 $p\le q<\infty$，逐点估计 $|T|^q\le M^{q-p}|T|^p$，积分后代入上界：

$$
\|T\|_q\le \bigl[2(2\pi)^{1/p}\bigr]^{1-p/q}
n^{1/p-1/q}\|T\|_p.
$$

取约定 $1/\infty=0$，同一结论覆盖 $q=\infty$。$T=0$ 的情况显然成立，$n=0$ 则是常函数，其各归一化范数相等。这个由次数控制的逆向比较称为 Nikol'skii 不等式。

## 53.3 不能把次数的指数再降低

对整数 $m\ge2$，定义归一化 Fejér 核

$$
F_m(t)=\left|\frac1m\sum_{j=0}^{m-1}e^{ijt}\right|^2
=\left(\frac{\sin(mt/2)}{m\sin(t/2)}\right)^2,
$$

其中商在 $t=0$ 按连续值一理解。展开有限和可知

$$
F_m(t)=\sum_{k=-(m-1)}^{m-1}\frac{m-|k|}{m^2}e^{ikt}.
$$

它的次数是 $m-1$，且 $0\le F_m\le1$，在零点取一。对 $0<|t|\le\pi$，由 $\sin(|t|/2)\ge |t|/\pi$，

$$
F_m(t)\le\min\left(1,\frac{\pi^2}{m^2t^2}\right).
$$

反过来，当 $|t|\le1/m$ 时，利用 $\sin u\ge2u/\pi$ 在 $[0,\pi/2]$ 内成立及 $\sin u\le u$，有 $F_m(t)\ge (2/\pi)^2$。因此对 $p\ge1$，

$$
(2/\pi)^{2p}\frac1{\pi m}
\le\int_{\mathbb T}F_m^p\,d\mu
\le \frac1m\left(1+\frac1{2p-1}\right).
$$

右边是把 $[0,\pi]$ 分为 $[0,\pi/m]$ 与其余部分，再将后者的幂函数积分延伸到无穷所得。对每个固定 $p<\infty$，这给 $\|F_m\|_p\asymp_p m^{-1/p}$；无穷范数则等于一。

于是对 $1\le p<q\le\infty$，取 $m=n+1$，范数比 $\|F_{n+1}\|_q/\|F_{n+1}\|_p$ 至少为常数乘 $n^{1/p-1/q}$。故上一节的指数最优。这里的锐性指次数的幂次，不能由此断言 53.2 的显式常数也最优。

## 53.4 另一个恰好能求出常数的情形

当 $p=2,q=\infty$，Parseval 公式及有限和 Cauchy–Schwarz 不等式直接给

$$
|T(t)|\le\sum_{k=-n}^n|c_k|
\le\sqrt{2n+1}\left(\sum_{k=-n}^n|c_k|^2\right)^{1/2}
=\sqrt{2n+1}\|T\|_2.
$$

取 $T(t)=\sum_{k=-n}^ne^{ikt}$，在 $t=0$ 处达到等号，故常数确为 $\sqrt{2n+1}$。这条精确结论与前面的幂次一致，也说明在特殊的 Hilbert 范数下，可以利用正交性求出更细的常数而不只是峰宽估计。

## 53.5 习题

<div data-mb-exercise="ch53-ex01">

为什么对复系数三角多项式不能简单把实导数不等式中的平方直接换成复数平方？用相位旋转证明本章所需的模长导数界。

</div>

<div data-mb-exercise="ch53-ex02">

从大值圆弧重新推导 $p=1,q=2$ 的显式范数比较，核对次数指数。若改用未归一化的 $dt$，常数如何变？

</div>

<div data-mb-exercise="ch53-ex03">

展开 $F_m$ 的有限和，证明相应的 Fourier 系数，并算出 $\|F_m\|_1$ 的精确值。

</div>

<div data-mb-exercise="ch53-ex04">

利用 53.3 的上下界，给出 $p=2,q=4$ 时范数比的显式正下界及次数幂次，说明指数不可下降。

</div>

<div data-mb-exercise="ch53-ex05">

在 $p=2,q=\infty$ 的精确不等式中，刻画非零取等的三角多项式。允许用复系数和平移。

</div>

[本章习题解答](SOLUTIONS.md#第五十三章)
