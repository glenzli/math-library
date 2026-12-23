# 第十三章　沿一条竖线反演，为什么跳点只读出两个极限的平均

上一章在实轴上取高阶导数。这一章使用另一种数据：先固定变换参数的实部，沿着虚部做一次 Fourier 反演。会碰到的难处不在复平面上选哪条线，而在无穷远处的积分是否收敛。适当衰减高频，可以把这个问题改成一个对称正核的极限，并直接读出函数在跳点处究竟能恢复什么。

## 13.1 固定实部，就是先给原函数加权

设 $f$ 在半轴上可测且有指数阶，取 $\sigma$ 大于其增长指数。把 $f$ 在负半轴延拓为零，记全线函数为 $\widetilde f$，并置 $g_\sigma(t)=e^{-\sigma t}\widetilde f(t)$。由增长估计，$g_\sigma\in L^1(\mathbb R)$。本章采用
$$
\widehat g(\omega)=\int_{\mathbb R}e^{-i\omega u}g(u)\,du
$$
的 Fourier 约定，逆公式的系数为 $1/(2\pi)$。若 $F(z)=\int_0^\infty e^{-zu}f(u)\,du$，则
$$
F(\sigma+i\omega)=\widehat g_\sigma(\omega).
\tag{13.1}
$$
所以一条竖线的数据是加权原函数的 Fourier 数据。若没有绝对收敛保证，不能直接把逆积分解释成通常的无穷区间积分。

## 13.2 给高频衰减，空间里就得到正核

令 $\eta>0$，从该竖线构造
$$
f_{\sigma,\eta}(t)=\frac{e^{\sigma t}}{2\pi}
\int_{\mathbb R}e^{i\omega t}e^{-\eta|\omega|}F(\sigma+i\omega)\,d\omega.
\tag{13.2}
$$
插入的指数权称为 Abel 正则化；它不是第八章的 Abel 型积分方程。由于 $|F(\sigma+i\omega)|\le\|g_\sigma\|_1$，此时积分绝对收敛。

**定理 13.1（Poisson 核与跳点反演）。** 有
$$
e^{-\sigma t}f_{\sigma,\eta}(t)=(P_\eta*g_\sigma)(t),\qquad
P_\eta(x)=\frac1\pi\frac{\eta}{\eta^2+x^2}.
\tag{13.3}
$$
若 $\widetilde f$ 在 $t$ 有两个有限的单侧极限，则
$$
\lim_{\eta\downarrow0}f_{\sigma,\eta}(t)
=\frac{\widetilde f(t-)+\widetilde f(t+)}{2}.
\tag{13.4}
$$
特别地，连续点恢复原值；若 $f(0+)$ 存在，零点得到其一半，因为延拓后的左极限是零。任意改动孤立一点的函数值，变换不会改变，反演也不能读回这个被单独指定的值。

**证明。** 将（13.1）的 Fourier 积分代入（13.2）。换序时，绝对值的双重积分至多是 $\|g_\sigma\|_1\int e^{-\eta|\omega|}d\omega<\infty$。拆开 $\omega$ 的正负半轴可直接算
$$
\frac1{2\pi}\int_{\mathbb R}e^{i\omega x-\eta|\omega|}d\omega
=\frac1{2\pi}\left(\frac1{\eta-ix}+\frac1{\eta+ix}\right)=P_\eta(x).
$$
于是得到（13.3）。$P_\eta$ 为偶函数，积分为一，两个半轴各占一半。固定 $\delta>0$ 后，整个 $|x|\ge\delta$ 区域的核质量为 $O(\eta/\delta)$，且在这个区域 $\sup P_\eta\le\eta/(\pi\delta^2)$。因此在 $g_\sigma\in L^1$ 的条件下，卷积的远处贡献至多 $\eta\|g_\sigma\|_1/(\pi\delta^2)$，趋于零。

对 $0<x<\delta$，$g_\sigma(t-x)$ 可一致贴近左极限；对 $-\delta<x<0$，贴近右极限。两侧实际的权均趋于 $1/2$，把 $\delta$ 取得足够小再让 $\eta\downarrow0$，就得到两侧极限的平均。乘回 $e^{\sigma t}$，因为 $e^{-\sigma t}$ 在该点连续，所取平均也恰好是 $\widetilde f$ 自己的平均。

## 13.3 什么时候能不用正则化

若 $\omega\mapsto F(\sigma+i\omega)$ 在全线上可积，则（13.2）直接用支配收敛去掉 $e^{-\eta|\omega|}$。以 $z=\sigma+i\omega$ 改写得到
$$
\frac1{2\pi i}\int_{\sigma-i\infty}^{\sigma+i\infty} e^{zt}F(z)\,dz
=\frac{\widetilde f(t-)+\widetilde f(t+)}2 ,
\tag{13.5}
$$
积分方向由下往上。这就是此绝对可积情形的 Bromwich 竖线公式。在本章的假设下，即便还没证实某条竖线上的无正则积分存在，仍可以用（13.2）–（13.4）恢复点值；此时不能只凭（13.4）断言任何一种直接截断极限也存在。对任何满足增长条件的 $\sigma$，一旦上述反演适用，结果都由时间域函数的极限确定，与选哪条线无关。经典的竖线反演及其他收敛条件可参阅 [NIST DLMF 的积分变换一节](https://dlmf.nist.gov/1.14#iii)。

**例题 13.2（同样是初值跳跃，尾部幂次就会不同）。** 当 $f(t)=1$（$t\ge0$）时，$F(z)=1/z$。取 $\sigma>0$ 时它的竖线数据不属于 $L^1$，但 Abel 反演在 $t>0$ 得一、$t<0$ 得零、$t=0$ 得 $1/2$。若改成 $f(t)=t e^{-\beta t}$，$\beta\ge0$，则 $F(z)=1/(z+\beta)^2$，$\sigma>0$ 时竖线数据绝对可积。这次延拓在零点连续，（13.5）直接恢复整个波形，包括零点的零值。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**13.1** 直接积分验证 $P_\eta$ 的总质量和两半轴各自质量，并证明 $\int_{|x|\ge\delta}P_\eta(x)dx\le 2\eta/(\pi\delta)$。

</div>

<div data-mb-exercise="ch13-ex02">

**13.2** 取 $b>0$，验证 $F(z)=e^{-bz}/z$ 是在 $b$ 时刻开启的常值信号的变换。给出 Abel 反演在 $t<b,t=b,t>b$ 的三个读数，并说明该竖线数据为何不是 $L^1$ 的。

</div>

<div data-mb-exercise="ch13-ex03">

**13.3** 在 $\alpha,\beta\ge0$ 时反演 $F(z)=((z+\alpha)(z+\beta))^{-1}$，分别讨论 $\alpha\ne\beta$ 与 $\alpha=\beta$。指出哪一步保证常规竖线积分绝对收敛，并核对两种答案在 $\beta\to\alpha$ 时相容。

</div>

<div data-mb-exercise="ch13-ex04">

**13.4** 记 $h(t)=e^{-\sigma t}f(t)$（$t\ge0$）。额外假定 $h$ 为 $C^2$，$h,h',h''$ 均绝对可积。对（13.1）分部积分两次，得到决定竖线绝对可积性的首项。在这些假设下，证明其绝对可积当且仅当 $h(0)=0$。

</div>

<div data-mb-exercise="ch13-ex05">

**13.5** 即使 $f$ 没有单侧极限，也可在加权 $L^1$ 中恢复。用卷积表示、$L^1$ 的平移连续性以及 $P_\eta$ 的尾质量界，证明 $\|e^{-\sigma(\cdot)}f_{\sigma,\eta}-g_\sigma\|_1\to0$。

</div>
