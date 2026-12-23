# 第十八章　频率慢慢换，什么量能在很长时间里几乎不变

把一只振子的频率缓慢提高，能量通常会跟着提高，不能拿能量本身作守恒检验。常频时的比值 $E/\omega$ 给出了更好的候选，但它在某些相位上增、在另一些相位上减。要证明经历很长时间也不会积出很大误差，不能只说正负看起来会抵消；我们从可计算的刻度缺陷给出一个对初始相位统一的误差界。

## 18.1　把一个几乎正确的刻度当作误差证书

沿用[上一章](17_time_dependent_oscillator_and_ermakov_invariant.md)的频率、位置、动量和变换。对任意正刻度 $\rho$，缺陷 $\mathcal R_\rho$ 不必为零；它的大小决定 $I_\rho$ 能漂移多少。

**引理 18.1（积分缺陷控制相对漂移）。** 若 $(q,p)$ 是非零解，记
$$
D_\rho(t)=\int_{t_0}^t |\rho(s)\mathcal R_\rho(s)|\,ds,\qquad t\ge t_0.
$$
则
$$
 e^{-D_\rho(t)}\le\frac{I_\rho(t)}{I_\rho(t_0)}\le e^{D_\rho(t)} .
\tag{18.1}
$$

**证明。** 非零解不会在任何时刻同时有 $q=p=0$，否则唯一性使它是零解。变换 (17.2) 可逆，故 $I_\rho>0$。由 (17.4) 及 $|QP|\le(Q^2+P^2)/2=I_\rho$，有 $|(\log I_\rho)'|\le|\rho\mathcal R_\rho|$。积分并取指数即得 (18.1)。这里估的是实际解在近似刻度下的读数，不假设这个近似刻度自己经过了精确的 Ermakov 方程。

## 18.2　用瞬时频率选刻度，缺陷自然有二阶小量

取固定 $S>0$，正函数 $\Omega\in C^2([0,S])$，且 $\inf_{0\le s\le S}\Omega(s)>0$。令 $\omega(t)=\Omega(\varepsilon t)$、$0\le t\le S/\varepsilon$，其中 $\varepsilon>0$ 取小。定义瞬时作用量
$$
J(t)=\frac{E(t)}{\omega(t)}
=\tfrac12\bigl(\omega(t)q(t)^2+p(t)^2/\omega(t)\bigr).
$$

**定理 18.2（长时间绝热界）。** 对每个非零解，有常数 $C$ 和 $\varepsilon_0>0$，仅依赖于 $\Omega$ 与 $S$，使对 $0<\varepsilon\le\varepsilon_0$，
$$
\sup_{0\le t\le S/\varepsilon}
\left|\frac{J(t)}{J(0)}-1\right|\le C\varepsilon.
\tag{18.2}
$$
特别地，能量比为 $E(t)/E(0)=\frac{\Omega(\varepsilon t)}{\Omega(0)}[1+O(\varepsilon)]$，所以即使作用量几乎不变，能量仍可以按有限比例变化。

**证明。** 取试探刻度 $\rho_{\mathrm a}(t)=\omega(t)^{-1/2}$。因为 $\omega^2\rho_{\mathrm a}=\rho_{\mathrm a}^{-3}$，缺陷就只剩 $\ddot\rho_{\mathrm a}$。链式法则给 $\|\rho_{\mathrm a}\mathcal R_{\rho_{\mathrm a}}\|_\infty\le C_1\varepsilon^2$；例如直接令 $g(s)=\Omega(s)^{-1/2}$，则 $\rho_{\mathrm a}\ddot\rho_{\mathrm a}=\varepsilon^2g(\varepsilon t)g''(\varepsilon t)$ 且乘积有界。对长为 $S/\varepsilon$ 的区间，(18.1) 的指数预算至多 $C_1 S\varepsilon$。

再比较 $I_{\rho_{\mathrm a}}$ 与 $J$。写 $Q_0=\sqrt\omega\,q,P_0=p/\sqrt\omega$、$\delta=\dot\omega/(2\omega^2)$，则 $\rho_{\mathrm a}$ 变换的两项是 $Q=Q_0,P=P_0+\delta Q_0$。所以
$$
I_{\rho_{\mathrm a}}-J=\delta Q_0P_0+\tfrac12\delta^2Q_0^2,
\qquad |I_{\rho_{\mathrm a}}-J|\le (|\delta|+\delta^2)J .
$$
由 $\Omega$ 有正下界及 $\dot\omega=\varepsilon\Omega'(\varepsilon t)$，$\delta=O(\varepsilon)$，统一于整个时间区间。取 $\varepsilon$ 足够小，上式让两者的比值在 $1\pm C_2\varepsilon$ 中。把 $J(t)/J(0)$ 拆成 $J(t)/I_{\rho_{\mathrm a}}(t)$、$I_{\rho_{\mathrm a}}(t)/I_{\rho_{\mathrm a}}(0)$、$I_{\rho_{\mathrm a}}(0)/J(0)$ 三个比值，它们都与一相差至多常数乘 $\varepsilon$，故得到 (18.2)。证明没有选择一个特殊相位，也没有要求时间只能固定不变。

**例 18.3（一个可以积出来的误差预算）。** 若 $\Omega(s)=1+s$，则 $\rho_{\mathrm a}=(1+\varepsilon t)^{-1/2}$，缺陷预算为
$$
D_{\rho_{\mathrm a}}(t)
=\int_0^t\frac{3\varepsilon^2}{4(1+\varepsilon u)^3}\,du
=\frac{3\varepsilon}{8}\bigl[1-(1+\varepsilon t)^{-2}\bigr].
$$
例如 $t=1/\varepsilon$ 时，频率已经加倍，而作用量的相对变化仍至多为常数乘 $\varepsilon$。这和立即将频率调成两倍的结果不同：若跳变时 $p=0$，瞬时 $J=\omega q^2/2$ 本身就会加倍，没有慢尺度预算可用。

## 18.3　相位形式提供另一种抵消读法

对非零解，可沿时间选连续实相位 $\theta$ 使 $Q_0=\sqrt{2J}\cos\theta,\ P_0=-\sqrt{2J}\sin\theta$。写 $\kappa=\dot\omega/(2\omega)$，直接微分得到
$$
\dot Q_0=\omega P_0+\kappa Q_0,\qquad
\dot P_0=-\omega Q_0-\kappa P_0,\qquad
\frac{d}{dt}\log J=2\kappa\cos(2\theta),\qquad
\dot\theta=\omega-\kappa\sin(2\theta).
$$
因此扣除小的相位修正 $\delta\sin(2\theta)$ 后，
$$
\frac d{dt}\bigl(\log J-\delta\sin(2\theta)\bigr)
=2\kappa\delta\sin(2\theta)\cos(2\theta)-\dot\delta\sin(2\theta).
\tag{18.3}
$$
右侧中的 $\kappa\delta$ 与 $\dot\delta$ 都是 $O(\varepsilon^2)$，在长时间尺度上积分仍只给 $O(\varepsilon)$。这份抵消与 (18.1) 并非巧合：由 $Q_0P_0=-J\sin(2\theta)$ 可见，$\log I_{\rho_{\mathrm a}}$ 在一阶上正是 $\log J-\delta\sin(2\theta)$。作用量接近不意味着相位也必须贴住某个固定正弦函数；(18.2) 说的是相平面椭圆的径向读数。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 对 $\rho_{\mathrm a}=\Omega(\varepsilon t)^{-1/2}$，用 $\Omega,\Omega',\Omega''$ 写出 $\rho_{\mathrm a}\mathcal R_{\rho_{\mathrm a}}$，并说明为何需要 $\Omega$ 的正下界。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 在例 18.3 中取 $t=S/\varepsilon$，给出 $I_{\rho_{\mathrm a}}(t)/I_{\rho_{\mathrm a}}(0)$ 的明确上下界，再给 $J(t)/J(0)$ 一个含 $\varepsilon,S$ 的可计算界。可假设 $0<\varepsilon\le1/2$。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 频率在一个时刻由 $\omega_-$ 跳到 $\omega_+$，且 $q,p$ 在该时刻连续。令 $\lambda=\omega_+/\omega_-$，求所有非零相点上 $J_+/J_-$ 的取值区间。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 从 $(Q_0,P_0)$ 的一阶系统直接推导两条相位方程与 (18.3)，再用它在 $0\le t\le S/\varepsilon$ 上独立推出 (18.2)。

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 若慢变化在 $s=S$ 恰回到初频 $\Omega(S)=\Omega(0)$，说明终点能量与起点能量的关系。取一个中途频率确实不同的慢频程，解释为什么类似的能量相对误差 $O(\varepsilon)$ 不对整个行程成立。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
