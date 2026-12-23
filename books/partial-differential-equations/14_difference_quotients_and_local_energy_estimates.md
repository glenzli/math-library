# 第十四章　可以先平移，不能先求两次导：差商与局部能量

弱解的定义只要求一阶梯度可以积分。如果为了证明它有二阶导数，就先拿一阶导数当测试函数，通常已在摸不着的地方假定了结论。有限差商没有这个困难：平移本来就是合法操作，差商在步长固定时保留原来的 Sobolev 性质。关键是取得不随步长趋零而变坏的估计。本章首先给出从差商回到弱导数的准则，再说明怎样只用内区的数据控制能量。

## 14.1　差商怎样在积分里移到另一侧

设 $e_i$ 为第 $i$ 个坐标单位向量，$h\ne0$。在 $x,x+he_i$ 都有定义的地方记
$$
\delta_h^i u(x)=\frac{u(x+he_i)-u(x)}{h}.
$$
当测试函数 $\phi$ 紧支撑于区域内部且 $|h|$ 足够小时，在第一项换元即得
$$
\int (\delta_h^i u)\phi=-\int u\,\delta_{-h}^i\phi.
\tag{14.1}
$$
两处积分都可以限制在包含测试支撑及其平移的内区。对于乘积，记 $a_h(x)=a(x+he_i)$，则
$$
\delta_h^i(ab)=a_h\,\delta_h^i b+(\delta_h^i a)b .
\tag{14.2}
$$
这是从 $a_h b_h-ab$ 中先减再加 $a_hb$ 得到的。系数若不平移，(14.2) 一般就不对；椭圆方程的差商证明必须保留这个位置。

## 14.2　有弱导数则差商有界，反向也成立

**命题 14.1（局部 $L^2$ 差商准则）。** 设 $U\Subset V\Subset\Omega$ 为开集。在所有平移线段 $\{x+t he_i:0\le t\le1\}$（$x\in U$）均落在 $V$ 的足够小步长下，若 $u\in H^1_{\mathrm{loc}}(\Omega)$，则
$$
\|\delta_h^i u\|_{L^2(U)}\le \|\partial_i u\|_{L^2(V)},\qquad
\delta_h^i u\longrightarrow\partial_i u\quad\text{于 }L^2(U).
\tag{14.3}
$$
反过来，若 $u\in L^2_{\mathrm{loc}}(\Omega)$，并且沿某列 $h_\ell\ne0$、$h_\ell\to0$ 有 $\|\delta_{h_\ell}^i u\|_{L^2(U)}\le M$，则 $u$ 在 $U$ 上有 $L^2$ 弱导数 $\partial_i u$，其范数不超过 $M$。

**证明。** 对光滑 $u$，微积分基本定理给 $\delta_h^i u(x)=\int_0^1\partial_i u(x+t he_i)\,dt$。先用 Cauchy–Schwarz 平方，再对 $x$ 积分并逐个 $t$ 换元，就得到 (14.3) 的不等式。取一个在 $\overline V$ 的邻域内恒为一的光滑截止函数，乘在 $u$ 上，再延零并用光滑卷积逼近。所得光滑函数在 $V$ 中按 $H^1$ 收敛到 $u$。对每个固定小 $h$，平移和相减在 $L^2$ 中连续，故不等式传到 $u$。又因这个估计对 $h$ 一致，可以先把 $u$ 在 $H^1(V)$ 里用光滑函数逼近，再让该光滑函数的差商在 $U$ 中收敛到导数；三角不等式给出 (14.3) 的强收敛。

证明反向时，对任意 $\phi\in C_c^\infty(U)$ 用 (14.1)；当 $h_\ell\to0$，$\delta_{-h_\ell}^i\phi$ 在含其支撑的固定紧集上一致收敛到 $\partial_i\phi$，故
$$
\left|-\int_U u\,\partial_i\phi\right|
=\lim_{\ell\to\infty}\left|\int_U(\delta_{h_\ell}^i u)\phi\right|
\le M\|\phi\|_{L^2(U)}.
$$
左边所给的线性泛函由稠密性延拓到 $L^2(U)$，用 Riesz 表示得到一个范数不超过 $M$ 的 $L^2$ 函数。按照弱导数的定义，它就是 $\partial_i u$。这个证明没有把有界差商误当作必然强收敛。

## 14.3　截止以后，一阶能量能从哪里来

设实矩阵 $A(x)$ 满足 $\xi\cdot A(x)\xi\ge\lambda|\xi|^2$、$\|A(x)\|_{\mathrm{op}}\le\Lambda$，其中 $\lambda>0$。若 $u\in H^1_{\mathrm{loc}}(\Omega)$、$f\in L^2_{\mathrm{loc}}(\Omega)$，并对紧支撑测试函数满足
$$
\int_\Omega A\nabla u\cdot\nabla\phi=\int_\Omega f\phi ,
$$
则称 $u$ 是 $-\operatorname{div}(A\nabla u)=f$ 的弱解。

**命题 14.2（局部能量估计）。** 对任意 $0\le\eta\le1$ 的紧支撑光滑截止函数，有
$$
\|\eta\nabla u\|_2^2
\le\frac{4\Lambda^2}{\lambda^2}\|u\nabla\eta\|_2^2
+\frac{2}{\lambda}\|f\eta\|_2\,\|u\eta\|_2 .
\tag{14.4}
$$
范数只需在含截止支撑的内区上取。

**证明。** 取 $\phi=\eta^2u$。它有紧支撑且属于 $H^1$；局部卷积逼近使弱形式也适用于该测试函数。写 $X=\|\eta\nabla u\|_2$、$Y=\|u\nabla\eta\|_2$。展开梯度并用椭圆性，得到 $\lambda X^2\le2\Lambda XY+\|f\eta\|_2\|u\eta\|_2$。利用 $2\Lambda XY\le(\lambda/2)X^2+(2\Lambda^2/\lambda)Y^2$，即得 (14.4)。这种做法也称 Caccioppoli 估计。令 $\eta$ 在小球上为一、支撑在较大的内球上，便可从外圈上的 $u$ 与内区数据 $f$ 控制小球上的一阶能量；完全没有利用物理边界条件。[下一章](15_interior_elliptic_h2_and_poisson_bootstrapping.md)将把同一种能量估计施加到差商上。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 对可积的紧支撑乘积直接换元证明 (14.1)。再用一维的 $a(x)=b(x)=x$ 说明 (14.2) 中若两项都不平移系数，会多漏掉哪一项。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 在 $(-1,1)$ 上取 $u(x)=|x|$，允许从更大区间取平移。求 $h>0$ 时 $\delta_h u$ 的三段公式，证明它在 $L^2(-1,1)$ 中逼近 $\operatorname{sgn}x$。再算 $\delta_h(\operatorname{sgn}x)$ 的平方范数，判断 $u$ 在零附近是否属于 $H^2$。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 对某方向，只知道沿 $h_j=2^{-j}$ 的差商范数有界。是否已能识别该方向的 $L^2$ 弱导数？若只知道某个固定非零步长差商有界，给出反例。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 对 $f=0$ 和 $B_r\subset B_R\Subset\Omega$ 两个同心球，取等于一于 $B_r$、在外圈线性下降到零的径向截止，证明 $\|\nabla u\|_{L^2(B_r)}\le 2\Lambda\|u\|_{L^2(B_R)}/(\lambda(R-r))$。说明为什么准许这个 Lipschitz 截止。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 设 $v=u-c$，其中 $c$ 是任意实常数。证明局部能量估计左端不变，但可以在右端用 $u-c$ 替换 $u$；当 $f=0$ 时，哪个 $c$ 使右端最小？若 $\nabla\eta$ 恒为零又如何？

</div>
