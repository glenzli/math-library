# 第二章　延迟反馈的指数稳定与特征模态

在 $x'(t)=-3x(t)+x(t-1)$ 中，从左端读数为 $1$、当下读数为 $0$ 的历史出发，有 $x'(0+)=1$。虽然当前项一直带着耗散系数 $-3$，解仍可能在能读到较大历史值时增长。因此，比起要求当前值逐点下降，更合适的是约束整个最近时间窗能保存多大的振幅。给这个窗加上时间权重，同一个估计就能同时衡量历史扰动和随后的衰减速度。

## 2.1 衰减率怎样进入时间窗

沿用[第一章](01_history_spaces_and_method_of_steps.md)的 $(\tau,a,g)$、历史空间 $X_\tau$ 及解映射 $T(t)$。若实数 $c$ 满足 $g(c)=ac$，则常历史 $\bar c(\theta)=c$ 产生常解，称为平衡。称平衡**指数稳定**，若存在常数 $C\ge1$、$\gamma>0$ 及 $r>0$，使每个满足 $\|\phi-\bar c\|_\infty<r$ 的历史都有

$$
\|T(t)\phi-\bar c\|_\infty\le C e^{-\gamma t}\|\phi-\bar c\|_\infty,\qquad t\ge0.
$$

若同样的 $C,\gamma$ 对所有历史适用，则称为全局指数稳定。先比较任意两条解，可以同时得到对平衡的估计。

<a id="dde-weighted-exponential-stability"></a>

**定理 2.1（加权分步估计）。** 设 $g\colon\mathbb R\to\mathbb R$ 全局 Lipschitz，常数为 $L\ge0$。若 $\eta\ge0$ 满足

$$
a-\eta\ge L e^{\eta\tau}, \tag{2.1}
$$

则对任意 $\phi,\psi\in X_\tau$ 和 $t\ge0$，有

$$
\begin{aligned}
|x^\phi(t)-x^\psi(t)|&\le e^{-\eta t}\|\phi-\psi\|_\infty,\\
\|T(t)\phi-T(t)\psi\|_\infty&\le e^{-\eta(t-\tau)_+}\|\phi-\psi\|_\infty,
\end{aligned} \tag{2.2}
$$

其中 $v_+=\max\{v,0\}$。若 $a>L$，则存在唯一的正数 $\eta_*$ 满足 (2.1) 中的等式，且方程有唯一平衡，并在速率 $\eta_*$ 下全局指数稳定。

**证明。** 记 $d=\|\phi-\psi\|_\infty$、$z(u)=e^{\eta u}(x^\phi(u)-x^\psi(u))$，其中 $u\ge-\tau$。在 $[-\tau,0]$ 上权重至多为 $1$，故 $|z|\le d$。令 $A=a-\eta$，$B=L e^{\eta\tau}$。在 $t\ge0$ 有

$$
z'(t)=-A z(t)+q(t),\qquad
q(t)=e^{\eta t}\bigl(g(x^\phi(t-\tau))-g(x^\psi(t-\tau))\bigr),
$$

且 $|q(t)|\le B |z(t-\tau)|$。假定在 $[-\tau,k\tau]$ 上已有 $|z|\le d$。在下一段，积分因子公式给出对 $r\in[0,\tau]$ 的估计

$$
|z(k\tau+r)|\le e^{-Ar}d+B d\int_0^r e^{-A(r-u)}\,du.
$$

当 $A>0$ 时，由 $B\le A$ 知右端至多为 $d[e^{-Ar}+(1-e^{-Ar})]=d$。当 $A=0$ 时，(2.1) 强制 $B=0$，右端仍为 $d$。归纳得 $|z(u)|\le d$ 对所有 $u\ge-\tau$ 成立。这就证明了 (2.2) 的第一式。若 $t\ge\tau$，整个历史窗中的时间满足 $t+\theta\ge t-\tau\ge0$，故窗内距离至多为 $e^{-\eta(t-\tau)}d$。若 $0\le t\le\tau$，窗内负时间部分使用初始距离 $d$，非负时间部分使用第一式，合起来仍至多为 $d$。

若 $a>L$，连续函数 $a-\eta-L e^{\eta\tau}$ 在 $\eta=0$ 为正，严格递减，且在 $\eta=a>0$ 非正。因此它在 $(0,a]$ 上有唯一零点 $\eta_*$。再令 $h(y)=ay-g(y)$，对于 $y>z$ 有 $h(y)-h(z)\ge(a-L)(y-z)$。于是 $h$ 严格递增，并分别在正、负无穷处趋于正、负无穷，因其与 $h(0)$ 的差至少按斜率 $a-L$ 偏离。连续性给出唯一零点 $c$。将 (2.2) 用于 $\psi=\bar c$，再用 $e^{-\eta_*(t-\tau)_+}\le e^{\eta_*\tau}e^{-\eta_*t}$，得到所声称的指数估计。$\square$

权重 $e^{\eta t}$ 将延迟项放大为 $e^{\eta\tau}$ 倍。当试图保证更快衰减时，这个放大因子也随之变大。条件 (2.1) 恰好使每一段的加权振幅都留在初始上界内。

## 2.2 用特征模态检验衰减结论

在线性方程 $x'(t)=-a x(t)+b x(t-\tau)$ 中，$b\in\mathbb R$。瞬时项和延迟项对指数函数的作用都可以直接计算。对 $\lambda\in\mathbb C$，定义特征函数

$$
\Delta(\lambda)=\lambda+a-b e^{-\lambda\tau}.
$$

将 $e^{\lambda t}$ 代入左端移项后的方程，结果等于 $e^{\lambda t}\Delta(\lambda)$。因此 $\Delta(\lambda)=0$ 当且仅当该复指数是复值方程的解，历史是它在 $[-\tau,0]$ 上的限制。由于系数实，取实部或虚部均给出实解。若 $\lambda$ 为实数且 $\lambda\ge0$，该历史产生始终不趋于零的解。若 $\operatorname{Re}\lambda\ge0$ 且 $\operatorname{Im}\lambda\ne0$，实部在 $t_n=2\pi n/|\operatorname{Im}\lambda|$ 的值为 $e^{t_n\operatorname{Re}\lambda}$，也不趋于零。任意小的非零实数倍仍是解，故这些模态排除零平衡的指数稳定。

<a id="dde-nonnegative-feedback-threshold"></a>

**命题 2.2（非负线性反馈）。** 若 $b\ge0$，则线性方程的零解指数稳定，当且仅当 $a>b$。当 $a>b$ 时，以定理 2.1 中 $L=b$ 得到的 $\eta_*$ 为速率，可以达到全局估计，且没有更大的速率满足指数稳定定义。

**证明。** 若 $a>b$，定理 2.1 给出全局指数稳定。速率方程 $a-\eta_*=b e^{\eta_*\tau}$ 恰好等价于 $\Delta(-\eta_*)=0$。所以历史 $\phi(\theta)=e^{-\eta_*\theta}$ 产生解 $e^{-\eta_*t}$，其历史范数为 $e^{-\eta_*t}\|\phi\|_\infty$。任取 $\gamma>\eta_*$，将该历史乘以足够小的正数后仍有同样的范数比，故指数定义将要求 $e^{(\gamma-\eta_*)t}\le C$ 对所有 $t$ 成立，矛盾。若 $a=b$，则 $\Delta(0)=0$，非零常值解排除指数稳定。若 $a<b$，实函数 $\Delta$ 在 $0$ 的值为负，当 $\lambda\to+\infty$ 时趋于正无穷，所以有正实根，产生增长模态。$\square$

**例 2.3。** 取 $a=2$、$b=1/2$、$\tau=\log 2$。代入速率方程可得 $\eta_*=1$，因为 $2-1=(1/2)e^{\log 2}$。一般历史满足

$$
\|T(t)\phi\|_\infty\le e^{-(t-\log 2)_+}\|\phi\|_\infty.
$$

历史 $\phi(\theta)=e^{-\theta}$ 的初始范数为 $2$，解为 $e^{-t}$，其任一时刻的历史范数为 $2e^{-t}$。这条轨迹给出最大的可能衰减指数，即使其他历史衰减得更快。

**反例 2.4（延迟的负反馈可持续振荡）。** 取 $\omega>0$、$\tau=\pi/(2\omega)$、$a=0$、$b=-\omega$。若把延迟移除，方程 $x'=-\omega x$ 指数稳定。有延迟时，实函数 $x(t)=\cos(\omega t)$ 满足

$$
x'(t)=-\omega\sin(\omega t)
=-\omega\cos(\omega t-\pi/2)=-\omega x(t-\tau).
$$

它由连续历史产生，并以任意小的非零振幅继续振荡。对负反馈，$a>|b|$ 仍给出充分条件，非负反馈的充要判据则依赖 $b\ge0$。若要在负反馈下得到精确阈值，需要研究相位随 $\tau$ 移动时特征根怎样穿越虚轴，以及特征根的位置如何控制任意历史，而不仅是单个指数解。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 设 $x'=-3x-x(t-\log 2)$。在定理 2.1 中找到最大的允许指数，并在 $t=2\log 2$ 给出 $|x(t)|$ 和 $\|x_t\|_\infty$ 各自相对于初始历史范数的上界。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 设 $x'=-2x+3x(t-1)$。证明特征函数有唯一的正实根，并把它局限在 $(0,1)$ 内。构造范数可以任意小而后续振幅无界的初始历史。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 对方程 $x'=-(\pi/2)x(t-1)$，直接验证 $\cos(\pi t/2)$ 与 $\sin(\pi t/2)$ 都是由连续历史产生的解。证明这两个历史线性无关，找出其非零实线性组合的最小正周期，并判断零解是否指数稳定。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 固定 $a>L>0$，让 $\eta_*(\tau)$ 表示正延迟 $\tau$ 下定理 2.1 给出的等式速率。证明它严格递减，并求 $\lim_{\tau\to\infty}\tau\eta_*(\tau)$。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 令 $\tau=\log 2$、$a=2$、$g(y)=1+(y-1/2)/(1+|y-1/2|)$。证明 $g$ 的全局 Lipschitz 常数可以取 $1$，求唯一平衡，并写出速率 $1/2$ 下的显式历史范数估计。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
