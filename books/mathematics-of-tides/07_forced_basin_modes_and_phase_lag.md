# 第七章　海盆的水位怎样偏离平衡潮

第六章的平衡潮可以看成外天体说“水面应该挪到这里”，但水要横着流才能重新分布。若外力变得太快，海水来不及跟随；若外力碰上盆地自身喜欢振的频率，响应反而可能大得多。本章看两端封闭、一维、等深的理想海盆，把外加潮汐势投影到不同空间模态上，逐一辨认振幅、相位和耗散。

## 7.1 两端不能过水，外力却处处可以推水

取 $0\le x\le L$，平均深度 $H>0$、重力加速度 $g>0$。记水位偏差 $\eta(x,t)$、横向速度 $u(x,t)$，给定外潮汐势 $\Phi(x,t)$。在线性浅水模型中设速度的 Rayleigh 阻尼系数为 $\gamma\ge0$：
$$
\eta_t+H u_x=0,\qquad
u_t+\gamma u=-g\eta_x-\Phi_x,\qquad
u(0,t)=u(L,t)=0 .
\tag{7.1}
$$
外力在盆内是势梯度，不是第三章在口门指定的一条水位曲线。在本章的模型里，若把 $-\Phi/g$ 记为平衡潮形 $\eta_{\rm eq}$（其空间常数不影响驱动），动量方程右边等于 $-g(\eta-\eta_{\rm eq})_x$，但不能因此把瞬时的 $\eta$ 直接设为 $\eta_{\rm eq}$。

由水量方程积分可知空间平均水位保持初值：两端没有体积通量。故 $\Phi$ 的任何空间常数项都不会驱动水流，也不能使这只封闭盆地的平均水位随时间变动。

## 7.2 相同的空间形状，配成一个受迫振子

对 $m\ge1$ 记 $k_m=m\pi/L$、$\omega_m=\sqrt{gH}\,k_m$。以余弦读取水位和外势的系数、用正弦读取速度系数：例如
$$
\eta_m(t)=\frac2L\int_0^L \eta(x,t)\cos(k_m x)\,dx,\qquad
u_m(t)=\frac2L\int_0^L u(x,t)\sin(k_m x)\,dx.
$$
$\Phi_m$ 同样用余弦读取，令 $a_m(t)=-\Phi_m(t)/g$。

**命题 7.1（封闭盆地的受迫空间模态）。** 对式（7.1）的充分光滑解，每个 $m\ge1$ 满足
$$
\dot\eta_m=-Hk_m u_m,\qquad
\dot u_m+\gamma u_m=k_m(g\eta_m+\Phi_m),\qquad
\ddot\eta_m+\gamma\dot\eta_m+\omega_m^2\eta_m=\omega_m^2 a_m(t).
\tag{7.2}
$$
反过来，若外势只含有限个余弦模式和一个空间常数项，可用相同有限组 $\eta_m,u_m$ 的解及任意保持不变的平均水位构造式（7.1）的有限模态解。

**证明。** 水量方程乘 $\cos(k_mx)$ 积分，分部积分时 $u$ 在两端为零，剩下 $k_m$ 倍的速度正弦系数。动量方程乘 $\sin(k_mx)$ 积分，分部积分的边界项因正弦在两端为零而消失，右边成为 $k_m(g\eta_m+\Phi_m)$。第一式求导，再以第二式和 $H k_m^2g=\omega_m^2$ 代入，即得第三式。反向把 $\eta_m\cos(k_m x)$ 和 $u_m\sin(k_m x)$ 代入式（7.1），逐模态验证，常数水位和常数势单独满足零导数条件。证毕。

这里的固有频率对应两端封闭，而不是第三章的开口受驱、封闭一端问题。下面只求给定空间模态的响应，不把一维等深模型当成实际复杂海盆。关于平衡潮如何进入浅水方程，也可看 Scripps 的[潮汐动力学讲义](https://fem-po.ucsd.edu/Ch1.html)。

## 7.3 峰值频率和四分之一周期的相位滞后是两件事

固定一个 $m$，略去下标，令 $\omega=\omega_m>0$。设模态平衡潮是 $a(t)=a_0\cos(\sigma t)$，其中 $a_0>0,\ \sigma>0$。采用 $e^{-i\sigma t}$ 的时间约定，求
$\eta(t)=\operatorname{Re}(a_0\,Q(\sigma)e^{-i\sigma t})$。代入式（7.2）得
$$
Q(\sigma)=\frac{\omega^2}{\omega^2-\sigma^2-i\gamma\sigma}.
\tag{7.3}
$$
当 $\gamma>0$ 时分母永不为零，得到唯一同频响应。任意该模态的其它解是这条稳态加齐次解；齐次特征方程 $\lambda^2+\gamma\lambda+\omega^2=0$ 的根实部都负，重根时还允许乘一次 $t$，仍趋于零，所以稳态是长时间响应。

令 $\delta=\arg Q(\sigma)\in(0,\pi)$、$A=a_0|Q(\sigma)|$。实际稳态为 $A\cos(\sigma t-\delta)$，故 $\delta>0$ 对应滞后，在 $\sigma=\omega$ 时恰为 $\pi/2$。低频极限 $Q(0)=1$，给回平衡潮；高频时振幅衰减，滞后角趋于 $\pi$。这些符号取决于一致的时间约定：改用 $e^{i\sigma t}$ 时应把 $Q$ 同时共轭。

**命题 7.2（最大放大不一定在固有频率）。** 对 $\gamma>0$，若 $0<\gamma<\sqrt2\,\omega$，最大振幅比出现在
$$
\sigma_{\rm peak}=\sqrt{\omega^2-\gamma^2/2}.
\tag{7.4}
$$
若 $\gamma\ge\sqrt2\,\omega$，含静态极限的最大振幅比在 $\sigma=0$ 取得，正频率没有内部峰。

**证明。** $|Q|^2$ 的分母是 $(\omega^2-\sigma^2)^2+\gamma^2\sigma^2$。令 $z=\sigma^2\ge0$，要最小化 $z^2+(\gamma^2-2\omega^2)z+\omega^4$。这是一个开口向上的二次式，底点在约束区间内恰当且仅当 $\gamma\le\sqrt2\,\omega$；其中等号给边界零。于是式（7.4）成立，其他情形取边界。证毕。

若 $\gamma=0$、$\sigma=\omega$，此时不是一个振幅很大的同频稳态，而是同频稳态不存在。直接代入可验证一条特解为
$$
\eta(t)=\frac{a_0\omega}{2}\,t\sin(\omega t).
$$
任意齐次解都只会增加有界振荡，不能消掉这一随时间增长的项。增长到不再是小扰动时，式（7.1）的线性近似也不再可直接用于幅值预估。

## 7.4 滞后角还可以核对平均做功

对模态方程用 $\dot\eta$ 相乘，有
$$
\frac{d}{dt}\frac{\dot\eta^2+\omega^2\eta^2}{2}
+\gamma\dot\eta^2=\omega^2 a(t)\dot\eta .
\tag{7.5}
$$
这里的能量是这个标量振子的二次量（尚未乘回空间模态的归一化常数）。在 $\gamma>0$ 的稳态下，按周期平均，左边第一项为零。代入 $a(t)=a_0\cos(\sigma t)$ 和稳态 $\eta=A\cos(\sigma t-\delta)$，得到
$$
\left\langle \gamma\dot\eta^2 \right\rangle
=\frac{\gamma\sigma^2 A^2}{2}
=\frac{\omega^2 a_0\,\sigma A\sin\delta}{2}
=\left\langle\omega^2 a(t)\dot\eta\right\rangle .
$$
对给定相同驱动，滞后角不是额外的任意拟合参数；它和振幅一起，决定稳态如何从外力获得能量。反观空间常数外势，无论它在时间上怎样摆动，都没有对应的受迫振子。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 无阻尼、无外力，初始 $\eta(x,0)=A\cos(m\pi x/L)$、$u(x,0)=0$，其中 $m\ge1$。求 $\eta(x,t)$、$u(x,t)$，并核对均值与两端不穿透条件。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 对单模态取 $\omega=2,\gamma=1,\sigma=2,a_0=3$。求稳态水位系数、滞后角及式（7.5）中平均耗散。这里 $\eta(0)$ 是稳态的哪一个相位点？

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 取 $\omega=3,\gamma=2$，求振幅比的正频峰位和峰值，及固有频率处的振幅比。同一股外力为何在这两个频率下不需要有同一个滞后角？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 取 $\gamma>0$，平衡潮为
$$
\eta_{\rm eq}(x,t)=a_0\left[\cos(\pi x/L)+\tfrac12\cos(2\pi x/L)\right]\cos(\sigma t).
$$
设初始平均水位偏差为零，写出两个非零模式的稳态和 $x=L$ 处的复振幅。为何端点的总振幅一般不是两个模态振幅直接相加？

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 无阻尼时，取一个非零模态频率 $\omega$，以 $a(t)=a_0\cos(\omega t)$ 驱动并从零水位偏差、零速度开始，求该模态的解。再改为只有随时间变化的空间常数外势 $\Phi(x,t)=b(t)$，判断整盆从零水位偏差、零速度开始的响应。

</div>
