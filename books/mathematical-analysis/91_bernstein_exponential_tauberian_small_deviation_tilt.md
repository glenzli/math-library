# 第九十一章 Bernstein 指数的指数 Tauber 小偏差反演

正稳定分布的 Laplace 变换可以给出小值事件的指数上界，第90章则用显式密度验证了半稳定情形的精确对数常数。但一般稳定指数并没有同样简单的概率密度公式。为了从 Laplace 指数得到匹配的反向界，我们引入指数倾斜概率：通过改变测度让原本极罕见的小值区域成为新分布的典型区域，再控制新分布的方差并将概率还原。结合第86章的正则变化导数等价，这个方法还适用于具有一般 Bernstein Laplace 指数的概率分布，产生精确的对数尺度 Tauber 结论。

## 91.1 指数倾斜及其均值方差

设 $X$ 是非负有限随机变量，$\mathbb Ee^{-tX}=e^{-\psi(t)}$ 对 $t\ge0$，其中 $\psi(0)=0$。在 $t>0$ 定义倾斜概率 $\mathbb P_t$，其密度相对于原概率为

$$
\frac{d\mathbb P_t}{d\mathbb P}
=\exp[-tX+\psi(t)].
$$

这是严格正且期望一的随机变量，因此两个概率在相同空间上等价。对于 $t>0$，因 $x^me^{-tx}$ 有界，Laplace 变换的前两阶导数可由积分下微分计算。令 $L(t)=e^{-\psi(t)}$，则

$$
\mathbb E_t X=-\frac{L'(t)}{L(t)}=\psi'(t),\qquad
\operatorname{Var}_t(X)=\frac{L''(t)}{L(t)}-\left(\frac{L'(t)}{L(t)}\right)^2=-\psi''(t).
$$

特别倾斜方差非负，对应 Laplace 指数的凹性。一般 Chernoff 上界为

$$
\mathbb P(X\le x)\le\exp(tx-\psi(t)).
$$

若 $t$ 使 $\psi'(t)=x$，指数在 $t$ 方向取得其最小值（当 $\psi$ 严格凹时唯一），这种倾斜使新均值恰好达到原来的稀有阈值。然而直接从均值并不能保证倾斜概率在阈值以下至少有固定质量，故在下界中需略微调低新均值。

## 91.2 正则变化下的倾斜集中

现在假设 $\psi$ 为 Bernstein 函数，在无穷端正则变化且指数 $\alpha\in(0,1)$。由第86章单调导数正则变化定理，

$$
\psi'(t)\sim\frac{\alpha\psi(t)}t,\qquad
-\psi''(t)\sim\frac{\alpha(1-\alpha)\psi(t)}{t^2}.
$$

特别 $\psi(t)\to\infty$、$\psi'(t)\to0$，并且 $\psi'$ 最终严格递减；实际上 Lévy 表示下非零 Lévy 测度使 $\psi''(t)<0$ 对所有 $t>0$ 成立，而指数小于一排除了只有漂移的情况。因此给定充分小的 $x>0$，存在唯一 $t_x>0$（在大参数区间内），满足 $\psi'(t_x)=x$，且 $t_x\to\infty$。

在倾斜概率下，均值 $m_t=\psi'(t)$、方差 $v_t=-\psi''(t)$，因此

$$
\frac{v_t}{m_t^2}\sim\frac{1-\alpha}{\alpha\psi(t)}\longrightarrow0.
$$

由 Chebyshev 不等式，对任意固定 $\delta\in(0,1)$，

$$
\mathbb P_t((1-\delta)m_t\le X\le(1+\delta)m_t)\longrightarrow1
\quad(t\to\infty).
$$

这表明在强指数倾斜下，随机变量相对其均值集中。正则变化中的指数内部性保证两条导数渐近以及 $\psi(t)\to\infty$，不能把证明不加调整地推广到指数零或一。

## 91.3 精确小偏差的对数首项

定义 $I(x)=\psi(t_x)-t_xx$，则由导数等价

$$
I(x)\sim(1-\alpha)\psi(t_x).
$$

Chernoff 界取 $t=t_x$，给 $-\log\mathbb P(X\le x)\ge I(x)$，其中零概率时左侧取无穷。为得反向，固定小的 $0<\epsilon<1/2$，取 $u=t_{(1-\epsilon)x}$，故 $m_u=(1-\epsilon)x$。选择 $\delta=\epsilon/2$，则 $(1+\delta)m_u<x$，区间事件

$$
E_x=\{(1-\delta)m_u\le X\le(1+\delta)m_u\}
$$

包含于 $\{X\le x\}$。倾斜集中给 $\mathbb P_u(E_x)\to1$。通过改变测度还原，

$$
\mathbb P(X\le x)\ge\mathbb P(E_x)
=\int_{E_x}e^{uX-\psi(u)}d\mathbb P_u
\ge e^{(1-\delta)u m_u-\psi(u)}\mathbb P_u(E_x).
$$

这不仅给下界，还表明当 $x$ 足够小时概率严格正。对负对数并除以 $\psi(t_x)$，需要比较 $u$ 与 $t_x$。由 $\psi'$ 指数 $\alpha-1<0$ 的正则变化和严格递减性，

$$
\frac{t_{(1-\epsilon)x}}{t_x}\longrightarrow (1-\epsilon)^{-1/(1-\alpha)}.
$$

证明可用常数倍夹逼：令 $b=(1-\epsilon)^{-1/(1-\alpha)}$，任取正的 $b_-<b<b_+$，对应的导数比极限 $b_\pm^{\alpha-1}$ 分别在 $1-\epsilon$ 的上下，故对充分小 $x$，逆函数单调性给 $b_-t_x<u<b_+t_x$。缩小夹逼即得等式。同样用 $\psi$ 的单调正则变化证明 $\psi(u)/\psi(t_x)\to (1-\epsilon)^{-\alpha/(1-\alpha)}$。还原概率的下界因此给

$$
\limsup_{x\downarrow0}\frac{-\log\mathbb P(X\le x)}{\psi(t_x)}
\le[1-(1-\delta)\alpha](1-\epsilon)^{-\alpha/(1-\alpha)}.
$$

这里 $\log\mathbb P_u(E_x)\to0$，除以趋于无穷的 $\psi(t_x)$ 不影响极限。令 $\epsilon\downarrow0$，结合 Chernoff 下界得到

$$
\boxed{-\log\mathbb P(X\le x)\sim (1-\alpha)\psi(t_x)
\sim I(x),\qquad \psi'(t_x)=x.}
$$

这就是本章针对 Bernstein 指数的指数 Tauber 小偏差公式。它确定负对数的等价关系，而不直接确定概率的多项式前因子或相对误差。

## 91.4 稳定模型及尺度变化

若 $\psi(t)=ct^\alpha$、$c>0$，则 $t_x=(c\alpha/x)^{1/(1-\alpha)}$，因此

$$
-\log\mathbb P(X\le x)\sim
(1-\alpha)c^{1/(1-\alpha)}
\alpha^{\alpha/(1-\alpha)}x^{-\alpha/(1-\alpha)}.
$$

当 $c=1$、$\alpha=1/2$ 时，右端为 $1/(4x)$，正好恢复上一章显式半稳定分布的对数尺度。

对于 $\psi(t)=t^\alpha+t^\beta$、$0<\beta<\alpha<1$，无穷端 $\psi(t)\sim t^\alpha$，且 $\psi'(t)\sim\alpha t^{\alpha-1}$，故小概率对数常数与指数 $\alpha$ 的纯稳定模型相同。低阶项可能影响次级渐近，但不改变此对数首项。

## 91.5 习题

<div data-mb-exercise="ch91-ex01">

从 Laplace 指数定义推导倾斜均值和方差；说明对于 $t>0$ 积分下两次微分不需要假设原变量具有有限二阶矩。

</div>

<div data-mb-exercise="ch91-ex02">

对 $\psi(t)=t^\alpha$，求倾斜均值、方差及相对方差，证明倾斜下的相对集中，并直接核对 Chernoff 的最优 $t$。

</div>

<div data-mb-exercise="ch91-ex03">

从正则变化和逆函数单调性严格证明 $t_{cx}/t_x\to c^{-1/(1-\alpha)}$（$c>0$ 固定），以及对应的 $\psi(t_{cx})/\psi(t_x)$ 极限。

</div>

<div data-mb-exercise="ch91-ex04">

严格核对事件 $E_x$ 包含于 $\{X\le x\}$ 以及测度还原的指数不等式，并说明为什么仅把倾斜均值直接设为 $x$ 不足以得到同样的下界。

</div>

<div data-mb-exercise="ch91-ex05">

设 $\psi(t)=3t^{2/3}+t^{1/3}$，求 $t_x$ 的首项及 $-\log\mathbb P(X\le x)$ 的精确对数首项。给出与忽略低阶项的纯稳定模型一致的常数。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
