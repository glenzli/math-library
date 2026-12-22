# 第十章　给定主部：先检验不能被消去的留数

在球面上指定几个极点的主部，往往把简单分式加起来就够了。一般紧黎曼曲面没有一个覆盖全局的坐标，分式不能这样搬到另一张图上。可以先用截断函数把各个局部主部安到正确的位置，但截断边缘会破坏全纯性。问题于是分成两段：先识别这圈误差能否由一个全局光滑修正消去，再把可解条件读成原主部上的有限个留数。对函数，要拿误差和每条全纯微分配对；对微分本身，最终只剩一个总留数条件。

## 10.1 只用标量 Poisson 问题求解两种方程

本章设 $X$ 为紧连通黎曼曲面。沿用第九章的共形度量 $g_X=\varrho(z)(\mathrm dx^2+\mathrm dy^2)$、体积形式 $\mathrm dV=\varrho\,\mathrm dx\wedge\mathrm dy$，以及取非负符号的函数 Laplace 算子 $\Delta u=-\varrho^{-1}(u_{xx}+u_{yy})$。把外微分按型分成 $\mathrm d=\partial+\bar\partial$。例如 $z=x+iy$ 时，
$$
\partial u=u_z\,\mathrm dz,\qquad
\bar\partial u=u_{\bar z}\,\mathrm d\bar z,\qquad
\partial\bar\partial u=u_{z\bar z}\,\mathrm dz\wedge\mathrm d\bar z
=\frac i2\,(\Delta u)\,\mathrm dV.
\tag{10.1}
$$
最后一步用 $u_{z\bar z}=(u_{xx}+u_{yy})/4$ 及 $\mathrm dz\wedge\mathrm d\bar z=-2i\,\mathrm dx\wedge\mathrm dy$。因 $\mathrm d^2=0$，在函数上 $\bar\partial\partial u=-\partial\bar\partial u$。

第九章在证明定理 9.2 时建立了可用的输入：若 $h$ 是平均为零的光滑实函数，则有光滑 $u$ 满足 $\Delta u=h$，且可选 $u$ 平均为零。实部与虚部分别使用这条结论，就得到复值版本。以下不调用任意线丛的 Poisson 理论。

**引理 10.1（消去光滑的误差）。**

1. 光滑 $(1,1)$ 形式 $\beta$ 可写为 $\bar\partial\alpha$，其中 $\alpha$ 是光滑 $(1,0)$ 形式，当且仅当 $\int_X\beta=0$。
2. 光滑 $(0,1)$ 形式 $\eta$ 可写为 $\bar\partial u$，其中 $u$ 是全局光滑函数，当且仅当对每一全纯一微分 $\omega$ 有
   $$
   \int_X\eta\wedge\omega=0.
   \tag{10.2}
   $$

**证明。** 先看第一条。若 $\beta=\bar\partial\alpha$，则也等于 $\mathrm d\alpha$，因为复维一时 $(2,0)$ 形式为零；Stokes 定理给积分零。若积分为零，写 $\beta=h\,\mathrm dV$，可解 $\Delta v=-2ih$。由 (10.1)，$\partial\bar\partial v=\beta$，故 $\alpha=-\partial v$ 就满足所需方程。

对第二条，若 $\eta=\bar\partial u$，则 $\eta\wedge\omega=\mathrm d(u\omega)$：$\partial u\wedge\omega$ 为零，且 $\omega$ 是闭形式。积分由 Stokes 为零。反过来，$\partial\eta=\mathrm d\eta$ 的积分为零。照第一条的标量构造取 $u$ 使 $\partial\bar\partial u=\partial\eta$。令 $\tau=\eta-\bar\partial u$，则 $\partial\tau=0$。在坐标中写 $\tau=a\,\mathrm d\bar z$，条件即 $a_z=0$，所以 $\bar\tau$ 是全局全纯一微分。由假设及刚证的必要性，
$$
\int_X\tau\wedge\bar\tau
=\int_X\eta\wedge\bar\tau-\int_X\bar\partial u\wedge\bar\tau=0.
$$
然而在每张保定向的复坐标图中，$\tau\wedge\bar\tau/(2i)=|a|^2\,\mathrm dx\wedge\mathrm dy$ 是非负体密度；若 $\tau$ 在某点非零，积分在一片开邻域上严格为正。故 $\tau=0$，即 $\bar\partial u=\eta$。

## 10.2 函数的主部要和全纯微分配对

在点 $p$ 选一个以 $p$ 为原点的复坐标 $z_p$。一个**函数主部**可用有限和 $\sum_{j=1}^{m_p}c_{p,j}z_p^{-j}$ 表示；本质是「亚纯函数芽模全纯函数芽」的一个类，换图时可能改变各个系数。若 $\omega$ 在 $p$ 全纯，$\operatorname{Res}_p(P_p\omega)$ 只依赖该类，因为加一项全纯函数后多出的微分没有留数。

**定理 10.2（紧曲面上的函数主部判据）。** 在有限个点 $p$ 规定函数主部 $P_p$。存在一份在别处全纯、在这些点有指定主部的亚纯函数 $f$，当且仅当对每一全纯一微分 $\omega$ 都有
$$
\sum_p\operatorname{Res}_p(P_p\omega)=0.
\tag{10.3}
$$
存在时，两个解之差为常数。

**证明。** 若有 $f$，则 $f\omega$ 是全局亚纯微分，只有规定点处可能有留数。第六章的紧曲面留数定理给 (10.3)。反过来，在各规定点取互不相交的坐标小圆盘，取支撑在对应圆盘内并在更小圆盘恒为 $1$ 的光滑截断 $\chi_p$。在去掉这些点的曲面上取 $P=\sum_p\chi_p P_p$，各项在自己的圆盘外置零。$\eta=\bar\partial P$ 光滑延拓过各点，因为在每个更小的穿孔盘内 $P=P_p$，于是 $\eta$ 在那里恒为零。

给定全纯微分 $\omega$，从 $X$ 挖去每个点处一个足够小的开圆盘。此时 $\eta$ 在挖去的部分恒为零，而在余下曲面上 $\eta\wedge\omega=\mathrm d(P\omega)$。余下曲面的边界是各个小圆的**顺时针**方向，故
$$
\int_X\eta\wedge\omega
=-2\pi i\sum_p\operatorname{Res}_p(P_p\omega).
\tag{10.4}
$$
由 (10.3) 和引理 10.1，有光滑 $u$ 满足 $\bar\partial u=\eta$，于是 $P-u$ 在其定义处全纯。在每个规定点附近，$\bar\partial u=0$，故 $u$ 在整个小盘内全纯，减去它不会改变主部。令 $f=P-u$ 即得。两份解之差没有主部且无其他极点，是紧连通曲面上的全纯函数；最大模原理使它为常数。

**例题 10.3（曲面改变，简单极点的答案会变）。** 在复环面 $\mathbb C/(\mathbb Z+\lambda\mathbb Z)$（$\operatorname{Im}\lambda>0$）的一个点，取从覆盖平移而来的局部坐标 $z$。能否只在这一点规定 $z^{-1}$，或规定 $z^{-2}$？

**解。** 此环面的全纯微分由 $\mathrm dz$ 生成（见第七章）。$z^{-1}\mathrm dz$ 的留数为 $1$，故第一种不可能。$z^{-2}\mathrm dz$ 的留数是零，对任意常数倍的 $\mathrm dz$ 亦为零，故第二种可以实现，而且不需在别处再引入极点。对球面，由第六章知全纯一微分空间为零，所以 (10.3) 为空条件；这解释了两种曲面行为为何不同。

## 10.3 微分的主部只检验一个总数

**定理 10.4（紧曲面上的微分主部判据）。** 在有限个点 $p$ 规定一微分的主部
$$
Q_p=\sum_{j=1}^{m_p}b_{p,j}z_p^{-j}\,\mathrm dz_p.
$$
存在一份在别处全纯、在这些点有指定主部的亚纯微分，当且仅当
$$
\sum_p\operatorname{Res}_p Q_p=0.
\tag{10.5}
$$
存在时，两个解的差是一份全纯一微分。

**证明。** 必要性正是第六章的留数定理。证明充分性时取截断和 $\theta=\sum_p\chi_p Q_p$，在穿孔曲面上这是光滑的 $(1,0)$ 形式。$\beta=\bar\partial\theta$ 在更小的穿孔盘上为零，故补为全局光滑 $(1,1)$ 形式。因为 $\partial\theta=0$，用与 (10.4) 相同的顺时针边界定向，得到 $\int_X\beta=-2\pi i\sum_p\operatorname{Res}_p Q_p=0$。引理 10.1 给光滑 $(1,0)$ 形式 $\alpha$ 使 $\bar\partial\alpha=\beta$，从而 $\theta-\alpha$ 为亚纯所需解。特别是在每个小盘上，$\bar\partial\alpha=0$，说明其系数是全纯函数，不会改动规定主部。差的断言因为两份微分的主部完全相消。

比如在两个不同点指定简单极点、留数分别 $1,-1$，总能找到这样的微分；若只指定一个二阶极点、同时规定其 $z^{-1}\,\mathrm dz$ 项为零，同样总能找到。这个结果不为所造微分的周期作任何指定；如需再规定一组 $a$ 周期，可用第九章的归一全纯微分逐项调整周期而不改变主部。

关于主部问题的其他证明，可对照 [Forster, *Lectures on Riemann Surfaces*](https://www.ed.math.lmu.de/m/~forster/books/riem/riemsurf.html) 第二部分关于指定主部的章节。下一章把这两种判据放进有限维线性代数，得到紧曲面上的 Riemann–Roch 公式。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 给定 $\beta=h\,\mathrm dV$ 且 $\int_Xh\,\mathrm dV=0$，用 $\Delta$ 的第九章号数写出标量方程及其生成的 $(1,0)$ 解 $\alpha$，并核对 $\bar\partial\alpha=\beta$ 的符号。如果 $h$ 的积分非零，为何换一种修正也无济于事？

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 在某点取两个坐标满足 $w=z+c z^2+O(z^3)$（$c\in\mathbb C$）。把函数主部 $w^{-2}$ 换成 $z$ 的负幂，并对 $\omega=(a+bz+O(z^2))\,\mathrm dz$ 分别以 $z,w$ 计算乘积的留数，说明坐标转换为何不能只比较单独的 $z^{-1}$ 系数。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 在例题 10.3 的复环面上，于两个不同点用覆盖坐标分别指定 $az^{-2}+bz^{-1}$ 与 $cw^{-3}+dw^{-1}$。求实现这两份主部的充要条件、所有可实现主部的空间维数，以及当可实现时某两份解的差。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 在球面的 $z=0$ 处指定微分主部 $(z^{-2}+3z^{-1})\,\mathrm dz$；在无穷远点用 $w=1/z$ 指定 $(e\,w^{-2}+b\,w^{-1})\,\mathrm dw$。何时可实现？写出一个全局微分并以两种坐标核对。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 设 $g\ge1$，在 $p$ 指定一份二阶函数主部 $a z^{-2}+b z^{-1}$。写出用全纯微分基 $\omega_j=(u_j+v_jz+O(z^2))\,\mathrm dz$ 检验可解性的齐次系统。若两个系数列 $(u_j)_j,(v_j)_j$ 线性无关，能否得到一个仅在 $p$ 有极点且极点阶数不超过二的非恒定函数？

</div>
