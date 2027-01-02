# 第九十一章　Bernstein 指数的指数型 Tauber 定理与小值概率

第89章利用 Laplace 变换给出小值概率的指数上界，第90章则在稳定指数 $1/2$ 的情形确定精确对数渐近常数。本章引入指数倾斜测度，通过选择倾斜参数使小值事件附近成为典型区域，再由均值、方差估计和测度变换获得原概率的下界。结合第86章的导数渐近公式，证明适用于一般 Bernstein Laplace 指数的指数型 Tauber 定理。

## 91.1　指数倾斜及均值方差

设 $X$ 是非负有限随机变量，$\mathbb Ee^{-tX}=e^{-\psi(t)}$ 对 $t\ge0$，其中 $\psi(0)=0$。在 $t>0$ 定义倾斜概率 $\mathbb P_t$，其相对于原概率的 Radon–Nikodym 导数为

$$
\frac{d\mathbb P_t}{d\mathbb P}
=\exp[-tX+\psi(t)].
$$

该密度严格正且期望等于一，因此两个概率测度在同一可测空间上等价。对任意紧正参数区间 $[t_0,t_1]$（$t_0>0$），$X^me^{-tX}\le X^me^{-t_0X}$（$m=0,1,2$），后者为有界可积随机变量，故 Laplace 变换的前两阶导数可在积分号下求导。令 $L(t)=e^{-\psi(t)}$，则

$$
\mathbb E_t X=-\frac{L'(t)}{L(t)}=\psi'(t),\qquad
\operatorname{Var}_t(X)=\frac{L''(t)}{L(t)}-\left(\frac{L'(t)}{L(t)}\right)^2=-\psi''(t).
$$

特别倾斜方差非负，对应 Laplace 指数的凹性。对任意 $x\ge0,t>0$，由 $e^{-tX}\ge e^{-tx}$ 在事件 $\{X\le x\}$ 上成立，得到 Chernoff 上界

$$
\mathbb P(X\le x)\le\exp(tx-\psi(t)).
$$

由于 $tx-\psi(t)$ 为凸函数，若存在 $t>0$ 使 $\psi'(t)=x$，则该点为全局最小点（当 $\psi$ 严格凹时唯一），这种倾斜使倾斜均值恰好达到原小值事件的阈值。仅凭均值并不能保证倾斜概率在阈值以下具有统一正下界，故在下界中需适当减小倾斜均值。

## 91.2　正则变化与倾斜集中

以下假设 $\psi$ 为 Bernstein 函数，在无穷端正则变化且指数 $\alpha\in(0,1)$。由第86章 Bernstein 函数的导数渐近定理，

$$
\psi'(t)\sim\frac{\alpha\psi(t)}t,\qquad
-\psi''(t)\sim\frac{\alpha(1-\alpha)\psi(t)}{t^2}.
$$

由正则变化和单调性，$\psi(t)\to\infty$、$\psi(t)/t\to0$，所以 $\psi'(t)\to0$。因为 $\psi(0)=0$ 且表示漂移 $b\ge0$ 满足 $b\le\psi(t)/t$，故 $b=0$；而 $\psi$ 无界保证 Lévy 测度非零，于是 $-\psi''(t)=\int s^2e^{-ts}d\nu(s)>0$ 对所有 $t>0$ 成立，$\psi'$ 严格递减。因此固定任意 $T>0$，$0<x<\psi'(T)$ 时存在唯一 $t_x>T$，满足 $\psi'(t_x)=x$，且 $t_x\to\infty$。

在倾斜概率下，均值 $m_t=\psi'(t)$、方差 $v_t=-\psi''(t)$，因此

$$
\frac{v_t}{m_t^2}\sim\frac{1-\alpha}{\alpha\psi(t)}\longrightarrow0.
$$

由 Chebyshev 不等式，对任意固定 $\delta\in(0,1)$，

$$
\mathbb P_t((1-\delta)m_t\le X\le(1+\delta)m_t)\longrightarrow1
\quad(t\to\infty).
$$

这表明在强指数倾斜下，随机变量相相对于其均值集中。正则变化中的指数严格介于零和一的条件保证两条导数渐近以及 $\psi(t)\to\infty$，该论证不能直接推广至指数零或一。

## 91.3　小值概率的精确对数渐近

定义 $I(x)=\psi(t_x)-t_xx$，则由导数渐近公式

$$
I(x)\sim(1-\alpha)\psi(t_x).
$$

Chernoff 界取 $t=t_x$，得到 $-\log\mathbb P(X\le x)\ge I(x)$，其中零概率时左侧取无穷。为求原概率的下界，固定 $0<\epsilon<1/2$，取辅助倾斜参数 $u=t_{(1-\epsilon)x}$，于是 $x$ 充分小时 $u$ 存在，且 $u\to\infty$、$m_u=(1-\epsilon)x$。选择 $\delta=\epsilon/2$，则 $(1+\delta)m_u<x$，区间事件

$$
E_x=\{(1-\delta)m_u\le X\le(1+\delta)m_u\}
$$

包含于 $\{X\le x\}$。由倾斜测度下的相对集中性知 $\mathbb P_u(E_x)\to1$。通过逆测度变换，

$$
\mathbb P(X\le x)\ge\mathbb P(E_x)
=\int_{E_x}e^{uX-\psi(u)}d\mathbb P_u
\ge e^{(1-\delta)u m_u-\psi(u)}\mathbb P_u(E_x).
$$

该下界同时表明当 $x$ 足够小时概率严格正。取负对数并除以 $\psi(t_x)$，需要比较 $u$ 与 $t_x$。由 $\psi'$ 指数 $\alpha-1<0$ 的正则变化和严格递减性，

$$
\frac{t_{(1-\epsilon)x}}{t_x}\longrightarrow (1-\epsilon)^{-1/(1-\alpha)}.
$$

下面利用固定倍数的夹逼证明：令 $b=(1-\epsilon)^{-1/(1-\alpha)}$，任取正的 $b_-<b<b_+$，对应的导数比极限 $b_\pm^{\alpha-1}$ 分别大于和小于 $1-\epsilon$，故对充分小 $x$，逆函数单调性给 $b_-t_x<u<b_+t_x$。令两个夹逼常数趋于 $b$ 即得等式。再由 $\psi$ 非减，对 $b_-$、$b_+$ 使用 $\psi(b_-t_x)\le\psi(u)\le\psi(b_+t_x)$，除以 $\psi(t_x)$ 后取上下极限，再令两常数趋于 $b$，得到 $\psi(u)/\psi(t_x)\to(1-\epsilon)^{-\alpha/(1-\alpha)}$。同时 $um_u/\psi(u)\to\alpha$。原概率的下界因此给

$$
\limsup_{x\downarrow0}\frac{-\log\mathbb P(X\le x)}{\psi(t_x)}
\le[1-(1-\delta)\alpha](1-\epsilon)^{-\alpha/(1-\alpha)}.
$$

这里 $\log\mathbb P_u(E_x)\to0$，除以趋于无穷的 $\psi(t_x)$ 不影响极限。对每个固定 $\epsilon$ 已先令 $x\downarrow0$；随后令 $\epsilon\downarrow0$（$\delta=\epsilon/2\downarrow0$），结合 Chernoff 界所给的负对数下界得到

$$
\boxed{-\log\mathbb P(X\le x)\sim (1-\alpha)\psi(t_x)
\sim I(x),\qquad \psi'(t_x)=x.}
$$

该指数型 Tauber 公式确定小值概率的负对数渐近等价关系，但不能直接确定概率本身的多项式前因子或相对误差。

## 91.4　稳定幂指数与尺度实例

若 $\psi(t)=ct^\alpha$，$c>0$、$0<\alpha<1$，则 $t_x=(c\alpha/x)^{1/(1-\alpha)}$，因此

$$
-\log\mathbb P(X\le x)\sim
(1-\alpha)c^{1/(1-\alpha)}
\alpha^{\alpha/(1-\alpha)}x^{-\alpha/(1-\alpha)}.
$$

当 $c=1$、$\alpha=1/2$ 时，右端为 $1/(4x)$，与上一章指数 $1/2$ 的显式分布的对数渐近式一致。

对于 $\psi(t)=t^\alpha+t^\beta$、$0<\beta<\alpha<1$，无穷端 $\psi(t)\sim t^\alpha$，且 $\psi'(t)\sim\alpha t^{\alpha-1}$，故小概率对数常数与指数 $\alpha$ 的纯稳定模型相同。低阶项可能影响更高阶的渐近式，但不改变此对数首项。

## 91.5　习题

<div data-mb-exercise="ch91-ex01">

**习题 91.1（倾斜均值与方差）。** 从 Laplace 指数定义推导倾斜均值和方差；说明对于 $t>0$ 积分下两次微分不需要假设原变量具有有限二阶矩。

</div>

<div data-mb-exercise="ch91-ex02">

**习题 91.2（稳定指数的倾斜集中）。** 对 $\psi(t)=t^\alpha$，求倾斜均值、方差及相对方差，证明倾斜下的相对集中，并直接核对 Chernoff 的最优 $t$。

</div>

<div data-mb-exercise="ch91-ex03">

**习题 91.3（逆鞍点的正则变化）。** 从正则变化和逆函数单调性严格证明 $t_{cx}/t_x\to c^{-1/(1-\alpha)}$（$c>0$ 固定），以及对应的 $\psi(t_{cx})/\psi(t_x)$ 极限。

</div>

<div data-mb-exercise="ch91-ex04">

**习题 91.4（事件包含及逆测度变换）。** 严格核对事件 $E_x$ 包含于 $\{X\le x\}$ 以及测度还原的指数不等式，并说明为什么仅把倾斜均值直接设为 $x$ 不足以得到同样的下界。

</div>

<div data-mb-exercise="ch91-ex05">

**习题 91.5（含低阶幂的对数首项）。** 设 $\psi(t)=3t^{2/3}+t^{1/3}$，求 $t_x$ 的首项及 $-\log\mathbb P(X\le x)$ 的精确对数首项。给出与忽略低阶项的纯稳定模型一致的常数。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
