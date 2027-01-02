# 第八十一章　完全 Bernstein 函数的幂渐近与对数幂修正

正则变化只确定固定尺度的比值极限，并不蕴含函数渐近于纯幂函数。本章利用完全 Bernstein 函数的指数积分表示，研究相位偏差何时对应于有限正的乘性渐近常数，并构造具有对数幂修正的正则变化函数。

## 81.1　相位偏差与幂次分解

设 $F$ 为非零完全 Bernstein 函数，$\xi$ 为其相位密度，沿用第78章的指数表示。固定 $\alpha\in[0,1]$，令 $u(s)=\xi(s)-\alpha$，则 $|u|\le1$。先在 $[0,R]$ 上积分，再令 $R\to\infty$，得

$$
\int_0^\infty\left[\frac1{1+s}-\frac1{x+s}\right]ds
=\log x.
$$

因此对所有 $x>0$ 有

$$
\log\frac{F(x)}{x^\alpha}
=\log F(1)+\int_0^\infty
\left[\frac1{1+s}-\frac1{x+s}\right]u(s)ds.
$$

虽然核的两项各自在无穷端不可积，它们的差为 $(x-1)/[(1+s)(x+s)]$，固定 $x$ 时有平方倒数衰减，故上述积分有明确的定义。该积分给出函数相对于纯幂函数的对数比值。

## 81.2　有限正乘性常数的充分条件

**定理 81.1。** 若

$$
\int_1^\infty\frac{|u(s)|}{s}\,ds<\infty,
$$

则存在正的有限常数 $C_\infty$ 使 $F(x)\sim C_\infty x^\alpha$ 当 $x\to\infty$，且

$$
C_\infty=F(1)\exp\left(\int_0^\infty \frac{u(s)}{1+s}\,ds\right).
$$

**证明。** 在 $x\ge1$ 时，差核非负且不超过 $1/(1+s)$，点态趋于 $1/(1+s)$。乘以 $|u|$ 可积（零附近有界、无穷远处由假设保证），故支配收敛给出对数比值趋于 $\log C_\infty$，取指数即得结论。

在零端有类似的可积性判据，相应权函数不同。若

$$
\int_0^1\frac{|u(s)|}{s}\,ds<\infty,
$$

则 $F(x)\sim C_0 x^\alpha$ 当 $x\downarrow0$，其中

$$
C_0=F(1)\exp\left(-\int_0^\infty\frac{u(s)}{s(1+s)}ds\right)>0.
$$

因为 $0<x\le1$ 时，差核非正，绝对值不超过 $1/s-1/(1+s)=1/[s(1+s)]$，并点态趋于该上界的负值。零端的可积性由假设保证，无穷远处由 $|u|\le1$ 和平方倒数衰减保证。再应用支配收敛定理即得所述结论。

加权绝对可积性并不要求相位偏差逐点趋零，故该判据亦适用于满足积分条件的振荡或尖峰。

## 81.3　固定符号偏差时的必要条件

当存在端点邻域，使 $u$ 在该邻域内几乎处处非负或几乎处处非正时，上述绝对可积性亦为比值趋于有限正常数的必要条件。以无穷端为例，设 $u(s)\ge0$ 对 $s\ge R\ge1$，则在 $x\ge1$ 下，尾积分

$$
\int_R^\infty\left[\frac1{1+s}-\frac1{x+s}\right]u(s)ds
$$

随 $x$ 非减。由单调收敛定理，其极限为 $\int_R^\infty u(s)/(1+s)ds$，允许为 $+\infty$。有界区间 $(0,R)$ 上，由支配收敛得到有限的极限。在 $s\ge R\ge1$ 时，有 $1/(2s)\le1/(1+s)\le1/s$。如果尾部加权积分发散，则 $\log(F(x)/x^\alpha)\to+\infty$，故 $F(x)/x^\alpha\to\infty$；若 $u\le0$ 在尾部成立，就对 $-u$ 使用相同论证，发散时比值趋零。因此在 $u$ 最终固定符号的条件下，比值趋于正有限常数等价于 $\int_1^\infty |u(s)|/s\,ds<\infty$。

零端类似：当 $x\downarrow0$，核的绝对值单调增加到 $1/[s(1+s)]$，而 $u$ 在 $(0,R)$ 固定符号（$0<R\le1$）；由 $1/(2s)\le1/[s(1+s)]\le1/s$，两种权重具有相同的可积性。单调收敛结合远离零的部分的支配收敛，给出正有限常数的充要条件 $\int_0^1|u(s)|/s\,ds<\infty$。偏差非负且发散时比值趋零；偏差非正且发散时比值趋无穷。两端的符号效应相反，来自差核的符号变化。若偏差不断改变符号，则上述必要性不能直接使用。

## 81.4　对数幂修正函数的构造

取 $0<\alpha<1$、$\beta\in\mathbb R$，选择 $T>e$ 足够大，使 $|\beta|/\log T\le\min(\alpha,1-\alpha)$，并规定

$$
\xi(s)=\alpha+\frac{\beta}{\log s}\quad(s\ge T),
$$

在 $0<s<T$ 任选 $[0,1]$ 内的可测相位。由指数表示定理，该密度确定一个非零完全 Bernstein 函数。相位在无穷端趋于 $\alpha$，故由上一章知相应函数正则变化。我们进一步证明

$$
F(x)\sim C x^\alpha(\log x)^\beta\quad(x\to\infty)
$$

对某个 $C\in(0,\infty)$（由归一化值及全部相位密度决定）。低端 $(0,T)$ 的偏差积分有有限极限；只需研究

$$
J(x)=\int_T^\infty
\left[\frac1{1+s}-\frac1{x+s}\right]\frac{ds}{\log s}.
$$

设 $x>T^2$，拆为

$$
\begin{aligned}
J(x)&=\int_T^x\frac{ds}{s\log s}
+\int_T^x\left[\frac1{1+s}-\frac1s\right]\frac{ds}{\log s}\\
&\quad-\int_T^x\frac{ds}{(x+s)\log s}
+\int_x^\infty\left[\frac1{1+s}-\frac1{x+s}\right]\frac{ds}{\log s}.
\end{aligned}
$$

第一项是 $\log\log x-\log\log T$。第二项的绝对积分在无穷端收敛，因为差为 $-1/[s(1+s)]$。第三项取绝对值，在 $(T,\sqrt x)$ 上不超过 $\sqrt x/(x\log T)$，在 $(\sqrt x,x)$ 上不超过 $2/\log x$；两者都趋零。最后一项非负，差核 $(x-1)/[(1+s)(x+s)]\le x/s^2$，故尾积分至多 $1/\log x$，也趋零。由此

$$
J(x)=\log\log x+c_T+o(1)
$$

其中 $c_T=-\log\log T+\int_T^\infty[(1+s)^{-1}-s^{-1}](\log s)^{-1}ds$ 为有限实常数。代入第81.1节的公式，得到对数比值 $\beta\log\log x$ 加一个有限常数及 $o(1)$，取指数即得结论。

若 $\beta=0$，所得渐近式化为纯幂渐近；若 $\beta\ne0$，相位偏差虽趋零，却不是无穷端绝对加权可积的，与第81.3节的必要性结论一致。对于端点 $\alpha=0$ 或 $\alpha=1$，相同构造分别要求 $\beta\ge0$ 或 $\beta\le0$（再选充分大的 $T$ 保证相位处于 $[0,1]$）。

## 81.5 习题

<div data-mb-exercise="ch81-ex01">

**习题 81.1（幂次分解公式）。** 将恒定相位 $\alpha$ 的积分显式求值，推导任意相位的幂次提取公式，说明两项核不可分开在无穷处积分。

</div>

<div data-mb-exercise="ch81-ex02">

**习题 81.2（两端的渐近乘性常数）。** 证明定理 81.1 的无穷端及零端充分条件，并分别写出渐近乘性常数。

</div>

<div data-mb-exercise="ch81-ex03">

**习题 81.3（固定符号偏差的必要条件）。** 证明固定符号相位偏差时加权绝对可积性的必要性，注意两个端点以及两个偏差符号各对应哪一种比值发散方向。

</div>

<div data-mb-exercise="ch81-ex04">

**习题 81.4（有限区间相位偏差）。** 取 $\xi(s)=\alpha+\beta\mathbf1_{(a,b)}(s)$，其中 $0<a<b$、$0\le\alpha,\alpha+\beta\le1$。直接求 $F(x)$，并核对两个端点乘性常数。

</div>

<div data-mb-exercise="ch81-ex05">

**习题 81.5（对数幂修正的渐近式）。** 证明 81.4 的 $J(x)-\log\log x$ 收敛至有限常数，进而得对数幂修正。取 $\alpha=1/2,\beta=2$，给出一个可行的 $T$，并求该例的 $F(x)/x^{1/2}$ 的极限类型及正则变化指数。

</div>

[本章习题解答](SOLUTIONS.md#第八十一章)
