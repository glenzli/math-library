# 第五十三章　第三类椭圆积分的 zeta 化简与参数极限

第一类椭圆积分给出振幅的时间坐标，第二类积分对这个时间坐标加权。若分母中再加入一个独立的参数，就得到第三类积分。这个参数可能使积分在端点附近变得很大，甚至在边界发散。本章利用 Jacobi zeta 的两个对称平移，在一段实参数范围内化简第三类积分，并用局部尺度变换求出另一个参数端点处的发散首项。

## 53.1 定义与微分规则

固定 $0\le m<1$，另取实参数 $\nu<1$（称为特征参数）。定义第三类不完全及完全椭圆积分

$$
\Pi(\nu;\phi\mid m)=\int_0^\phi
\frac{d\theta}{(1-\nu\sin^2\theta)\sqrt{1-m\sin^2\theta}},
\qquad
\Pi(\nu\mid m)=\Pi(\nu;\pi/2\mid m).
$$

被积式分母在实轴非零，故无须选择绕开极点的路径。取 $\phi=\operatorname{am}(u\mid m)$，由 [第五十章](50_jacobi_elliptic_amplitude_real_periods_and_limits.md) 的振幅导数，得到

$$
\frac{d}{du}\Pi(\nu;\operatorname{am}(u)\mid m)
=\frac1{1-\nu\,s(u)^2}.
$$

所以在实 $u$ 坐标，可把第三类积分看作新有理权重的原函数。特别 $\nu=0$ 时它就是 $u$（完全积分为 $K$）。

## 53.2 用对称 zeta 平移表达新权重

假定 $0<m<1$、$0<\nu<m$。由于 $s(v)$ 从 $0$ 到 $1$ 在 $0\le v\le K$ 严格递增，存在唯一 $v\in(0,K)$ 使 $\nu=m s(v)^2$。简记 $a=s(v),b=c(v),e=d(v)$，三者均正。

由 [第五十二章](52_jacobi_epsilon_zeta_and_addition_primitive.md) 的加法公式，

$$
Z(u+v)-Z(u-v)-2Z(v)
=-m\,s(u)a\bigl(s(u+v)+s(u-v)\bigr).
$$

而 Jacobi 加法公式给

$$
s(u+v)+s(u-v)=\frac{2s(u)be}{1-ms(u)^2a^2}.
$$

两式合并即

$$
Z(u+v)-Z(u-v)-2Z(v)
=-\frac{2m a b e\,s(u)^2}{1-\nu s(u)^2}.
$$

因此

$$
\frac1{1-\nu s(u)^2}
=1-\frac{a}{2be}\bigl(Z(u+v)-Z(u-v)-2Z(v)\bigr).
$$

这是一条关于实轴的恒等式，分母的合法性来自 $0<\nu<m<1$ 与 $b,e>0$。对于 $\nu$ 超出该范围不能直接使用这个实 $v$ 的选取，尽管原第三类积分仍可能有实定义。

## 53.3 完全积分的简化及 $\nu=m$ 边界

记 $L(u)=\int_0^u Z(t)\,dt$，它是偶的 $2K$ 周期函数。对上式从零积分到 $u$，

$$
\Pi(\nu;\operatorname{am}(u)\mid m)
=u+\frac{a}{be}\left(uZ(v)-\frac{L(u+v)-L(u-v)}2\right).
$$

这里两个平移积分的常数项 $L(v)$ 与 $L(-v)$ 因偶性抵消。取 $u=K$，由 $L(K+v)=L(K-v)$，完全积分成为

$$
\Pi(\nu\mid m)=K\left(1+\frac{s(v)Z(v)}{c(v)d(v)}\right),\qquad \nu=m s(v)^2.
$$

当 $v\uparrow K$，$s\to1,d\to k'=\sqrt{1-m}$，而 $c'(K)=-k'$，$Z'(K)=1-m-E/K$。因为 $c(K)=Z(K)=0$，有

$$
\frac{s(v)Z(v)}{c(v)d(v)}
\longrightarrow\frac{E/K-(1-m)}{1-m}.
$$

左边的第三类积分在固定 $m<1$、$\nu\uparrow m$ 时由支配收敛连续延拓，故得到

$$
\Pi(m\mid m)=\frac{E(m)}{1-m}.
$$

这也可用 [第四十九章](49_elliptic_second_kind_and_legendre_relation.md) 的积分微分关系核对：此时被积式为 $(1-m\sin^2\theta)^{-3/2}$，上述式子等价于此前用于求 $K'$ 的积分恒等式。

## 53.4 当特征参数从下方趋于一

固定 $0\le m<1$，让 $\nu=1-\delta$、$\delta\downarrow0$。以 $t=\pi/2-\theta$ 改写完全积分，再令 $t=\sqrt\delta\,s$，则

$$
\sqrt\delta\,\Pi(1-\delta\mid m)
=\int_0^{\pi/(2\sqrt\delta)}
\frac{ds}{(1+(1-\delta)\sin^2(\sqrt\delta\,s)/\delta)
\sqrt{1-m\cos^2(\sqrt\delta\,s)}}.
$$

对每个固定 $s\ge0$，被积式趋于 $1/((1+s^2)\sqrt{1-m})$。把积分域外的被积式定义为零。若 $0<\delta\le1/2$，在积分域内 $0\le\sqrt\delta\,s\le\pi/2$，用 $\sin t\ge2t/\pi$，可统一估计它至多为

$$
\frac1{(1+2s^2/\pi^2)\sqrt{1-m}},
$$

这是半轴上的可积函数。由支配收敛，

$$
\sqrt{1-\nu}\,\Pi(\nu\mid m)\longrightarrow \frac{\pi}{2\sqrt{1-m}}
\quad(\nu\uparrow1).
$$

所以发散的主尺度是 $(1-\nu)^{-1/2}$。本证明中 $m$ 被固定在 $[0,1)$，统一支配函数含 $(1-m)^{-1/2}$，不能直接宣布这个结果在 $m\uparrow1$ 的联合极限中也有同样的误差控制。

## 53.5 习题

<div data-mb-exercise="ch53-ex01">

直接从定义求出第三类不完全积分在振幅坐标 $u$ 中的导数，并验证 $\Pi(0;\operatorname{am}(u)\mid m)=u$。

</div>

<div data-mb-exercise="ch53-ex02">

将 zeta 加法式分别用于 $u+v$ 和 $u-v$，结合 $\operatorname{sn}$ 加法式，独立推导 53.2 的权重恒等式。

</div>

<div data-mb-exercise="ch53-ex03">

从权重式积分得到第三类不完全积分的表达式，并用 $L$ 的偶性与周期性推导完全积分的简化公式。

</div>

<div data-mb-exercise="ch53-ex04">

在 $\nu=m$ 的情况下，不利用 zeta 除法极限，而从第四十九章的 $K'$ 公式直接验证 $\Pi(m\mid m)=E/(1-m)$。

</div>

<div data-mb-exercise="ch53-ex05">

先对 $m=0$ 用 $x=\tan\theta$ 求 $\Pi(\nu\mid0)$ 的精确公式，再检查它符合 53.4 的发散首项。为什么此处联合极限仍需谨慎？

</div>

[本章习题解答](SOLUTIONS.md#第五十三章)
