# 第三十七章　绕圆周振动很多次时，驻波有多贴着墙

圆盘里角指数很高的模态，常被画成几乎只沿圆周走的一圈波。只看画法却分不清这里的“贴墙”是被硬磨成一个很窄的指数边层，还是有另一种宽度。正确尺度来自 Bessel 方程的转向点：角向项与频率项在 $kr\approx m$ 附近抵消。固定径向序号而只把角指数送到无穷，会同时看见频率的次项和一个有完整归一化的 Airy 剖面。

## 1　先说明使用的两个大阶数输入

沿用[上一章](36_circular_room_bessel_modes_and_robin_norms.md)的 $m,k,z=kR$。记 $c_*=2^{1/3}$，$\operatorname{Ai}$ 为在正轴衰减的 Airy 解。我们采用 NIST DLMF 的[大阶转向区展开](https://dlmf.nist.gov/10.19.iii)与[一致导数展开](https://dlmf.nist.gov/10.20.E7)：当 $m\to\infty$、$\xi$ 位于固定实紧区间时，
$$
 \begin{aligned}
 m^{1/3}J_m(m+\xi m^{1/3})
     &=c_*\,\operatorname{Ai}(-c_*\xi)+o(1),\\
 m^{2/3}J_m'(m+\xi m^{1/3})
     &=-c_*^2\,\operatorname{Ai}'(-c_*\xi)+o(1).
 \end{aligned} \tag{37.1}
$$
两处都是加性一致误差，在 Airy 函数取零的点不能把它写成相对误差。这是本章使用的特殊函数定理，不以形式上的微分近似代替它。

固定径向序号 $j\ge1$。记 $a_j,a_j'$ 分别为 $\operatorname{Ai}$、$\operatorname{Ai}'$ 的第 $j$ 个负零点，按从零往左排，记
$$
 D_j=-a_j/c_*,\qquad N_j=-a_j'/c_*,
$$
于是 $0<N_j<D_j$。Bessel 的[固定索引、大阶正零点展开](https://dlmf.nist.gov/10.21.vii)给第 $j$ 个正 Dirichlet 根和 Neumann 根分别为 $m+D_jm^{1/3}+o(m^{1/3})$、$m+N_jm^{1/3}+o(m^{1/3})$。这里不让 $j$ 随 $m$ 增长；另一种极限不必有这两个常数。

## 2　墙的系数要随 $m^{2/3}$ 增长，才能进入领先边界条件

对第 $j$ 支 Robin 模态，允许 $h_m=R\beta_m\ge0$ 随 $m$ 变化。设 $h_m/m^{2/3}\to\lambda\in[0,\infty]$；$\lambda=\infty$ 指比值发散。由固定 $m$ 的 Neumann、Dirichlet 夹界，其根 $z_m$ 可写成 $m+\xi_m m^{1/3}$，且极限点都在 $[N_j,D_j]$。

**命题 37.1（大角指数的 Robin 插值）。** $\xi_m$ 收敛。若 $\lambda<\infty$，极限 $\xi_*$ 是 $[N_j,D_j)$ 内唯一满足
$$
 \operatorname{Ai}'(-c_*\xi_*)=\frac{\lambda}{c_*}\operatorname{Ai}(-c_*\xi_*) \tag{37.2}
$$
的数。若 $\lambda=\infty$，则 $\xi_*=D_j$。

**证明。** 将边界式 $z_mJ_m'(z_m)+h_mJ_m(z_m)=0$ 除以 $m^{1/3}$。当 $\lambda$ 有限时，沿任一收敛子列用 (37.1)、$z_m/m\to1$，第一项趋于 $-c_*^2\operatorname{Ai}'(-c_*\xi_*)$，第二项趋于 $\lambda c_*\operatorname{Ai}(-c_*\xi_*)$。若极限是 $D_j$，Airy 函数为零而导数不为零，故不可能。其余区间可取导数与函数之比。令 $s=-c_*\xi$，这个比在 $s\in(a_j,a_j']$ 上满足
$$
 \frac{d}{ds}\left(\frac{\operatorname{Ai}'(s)}{\operatorname{Ai}(s)}\right)
 =s-\left(\frac{\operatorname{Ai}'(s)}{\operatorname{Ai}(s)}\right)^2<0.
$$
它在 $s=a_j'$ 为零，从右趋向 $a_j$ 时趋于 $+\infty$。故 (37.2) 恰有一个所需根，所有子列同极限。若 $\lambda=\infty$，改把原边界式除以 $h_m m^{-1/3}$；导数项趋零，只余 $\operatorname{Ai}(-c_*\xi_*)=0$，在夹区内只能是 $D_j$。$\square$

因此固定的有限 Robin 系数在这一尺度上与 Neumann 同领先，不能把“壁是 Robin”直接理解为下一项永远不同于两种极端。两项要同阶，必须比较的是 $h_m/m^{2/3}$。

## 3　用精确范数判断平方质量是否跑出了转向层

令 $b=-c_*\xi_*$，纯 Dirichlet 或纯 Neumann 分别取 $\xi_*=D_j$、$N_j$；Robin 用命题 37.1 的值。对归一化径向平方质量
$$
 \mu_m(dr)=\frac{r\,J_m(z_m r/R)^2}{I_m(z_m)}\,dr
$$
作变量 $t=m^{2/3}(1-r/R)$。这是距墙的无量纲尺度。记变换后密度为 $w_m(t)$，在 $t>m^{2/3}$ 补零。

**定理 37.2（距墙的平方质量极限）。** $w_m$ 在 $L^1([0,\infty))$ 中收敛，极限为
$$
 w_*(t)=
 \frac{c_*\,\operatorname{Ai}\bigl(c_*(t-\xi_*)\bigr)^2}
 {\operatorname{Ai}'(b)^2-b\operatorname{Ai}(b)^2},
 \qquad t\ge0 . \tag{37.3}
$$
也就是说，对固定径向序号，包含任意给定 $0<\eta<1$ 比例的径向平方质量的最小贴墙厚度，与 $R m^{-2/3}$ 的比值趋于 (37.3) 的 $\eta$ 分位数。

**证明。** 对固定 $t$ 紧区间，
$$
 z_m r/R=m+(\xi_m-t-\xi_m t\,m^{-2/3})m^{1/3}.
$$
由 (37.1)，$r\,J_m(z_m r/R)^2|dr/dt|$ 乘以 $m^{4/3}/R^2$ 后，在紧区间一致趋于 $c_*^2\operatorname{Ai}(c_*(t-\xi_*))^2$。另一方面，$m^{2/3}(1-m^2/z_m^2)\to2\xi_*$；代回 (36.2) 和 (37.1)，得
$$
 \frac{m^{4/3}}{R^2}I_m(z_m)
 \longrightarrow c_*\,[\operatorname{Ai}'(b)^2-b\operatorname{Ai}(b)^2].
$$
右侧为正：$b<0$，值与导数不会同时为零。两极限相除即得紧区间一致的密度式。还要排除有质量逃到 $t=\infty$。从 Airy 方程求导可得
$$
 \int_b^\infty \operatorname{Ai}(s)^2\,ds
 =\operatorname{Ai}'(b)^2-b\operatorname{Ai}(b)^2 .
$$
所以 (37.3) 的总积分恰为一。每个 $w_m$ 的总积分也为一；在固定紧区间一致收敛意味着外尾的质量趋于同一个极限外尾，令区间扩张就得到 $L^1$ 收敛。最后极限累积分布连续，且在每个非空区间都严格增加（Airy 零点孤立），因此任意内部概率的分位数收敛。$\square$

这里得到的是模态压力形状的径向 $L^2$ 质量，不把它直接等同于每一点的完整声学能量密度。证明也不是仅从图上看出指数：有限 $m$ 的精确范数与 Airy 极限在整体质量上对得上，才能断言离开这个尺度的比例可任意小。

## 习题

<div data-mb-exercise="ch37-ex01">

**37.1　转向半径离墙有多远。** 把径向方程中的 $k^2-m^2/r^2=0$ 所定义的转向半径 $r_{\rm turn}=m/k$，写成距墙厚度。对 $z_m=m+\xi_m m^{1/3}$、$\xi_m\to\xi_*$，求厚度的首项。

</div>

<div data-mb-exercise="ch37-ex02">

**37.2　边参数的三个量级。** 分别讨论固定 $\beta$、$\beta_m=\lambda m^{2/3}/R$、$\beta_m/m^{2/3}\to\infty$ 时根的领先 Airy 边界条件。

</div>

<div data-mb-exercise="ch37-ex03">

**37.3　用 Airy 方程验证归一化。** 计算 $s\operatorname{Ai}(s)^2-\operatorname{Ai}'(s)^2$ 的导数，推出 (37.3) 积分为一的恒等式。

</div>

<div data-mb-exercise="ch37-ex04">

**37.4　从淹没的尾部找中位厚度。** 设 $t_{1/2}$ 为 (37.3) 的中位数。证明当用半径区间 $[R(1-Lm^{-2/3}),R]$ 捕获模态平方质量时，取 $L<t_{1/2}$ 最终不足一半，取 $L>t_{1/2}$ 最终超过一半。

</div>

<div data-mb-exercise="ch37-ex05">

**37.5　已经有紧集一致收敛，还差哪一步。** 给出一列在 $[0,\infty)$ 上积分为一的密度，其在每个紧区间上一致收敛到积分小于一的密度。说明定理 37.2 的哪一步排除了这种行为。

</div>

[查看习题解答](SOLUTIONS.md#第三十七章)
