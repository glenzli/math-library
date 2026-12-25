# 第十二章　把频率按二的幂拆开

同样大小的两个波峰，一个每米变换两次，另一个每米变换两千次。只看 $L^2$ 大小，它们可能毫无差别；一旦求导，快的那个就会放大很多。与其对整个信号一一追踪频率，不如把相近频率装进同一条带，再问每一条带的大小该乘什么。从这里可以得到一个看得见各个尺度的 Sobolev 范数，并为下一章计算两个信号相乘做好准备。

## 12.1 用一把平滑的尺切频率

沿用前章的归一化 $\widehat f(\xi)=\int f(x)e^{-2\pi i x\cdot\xi}\,\mathrm dx$，在 $\mathbb R^d$ 上工作。取一个径向、沿半径非增的光滑截断 $\chi$，令 $0\le\chi\le1$，在 $|\xi|\le1$ 时等于 $1$，在 $|\xi|\ge2$ 时为 $0$。定义乘子
$$
b_0(\xi)=\chi(\xi),\qquad
b_j(\xi)=\chi(2^{-j}\xi)-\chi(2^{1-j}\xi)\quad(j\ge1),
\qquad
\widehat{\Delta_j f}=b_j\widehat f.
\tag{12.1}
$$
高频块 $j\ge1$ 支撑在闭环带 $2^{j-1}\le|\xi|\le2^{j+1}$，低频块 $j=0$ 支撑于 $|\xi|\le2$。低通和 $S_J=\sum_{j=0}^J\Delta_j$ 的乘子恰好是 $\chi(2^{-J}\xi)$，这是一个望远镜和。于是 $\sum_{j\ge0}b_j(\xi)=1$，每点至多三个乘子非零，且各项非负。

这些块也可以用卷积定义。用 $\check{\phantom a}$ 表示反 Fourier 变换，令 $k=\check\chi$、$\psi(\xi)=\chi(\xi)-\chi(2\xi)$。$S_J$ 的核为 $2^{Jd}k(2^Jx)$，而 $\Delta_j$ 在 $j\ge1$ 时的核为 $2^{jd}\check\psi(2^jx)$。这些核的 $L^1$ 范数不随标号变化，因为逆变换是 Schwartz 函数、尺度变化又恰好被体积抵消。高频块的核积分为 $\psi(0)=0$，这一点在线性估计中允许先减去常量，再测函数的摆动。对 $L^2$ 函数，$S_Jf\to f$ 在 $L^2$ 中成立，由 Plancherel 和受控收敛直接得到。

## 12.2 导数阶数变成对频带的权重

对实数 $s$，定义
$$
\|f\|_{H^s}^2=\int_{\mathbb R^d}(1+|\xi|^2)^s|\widehat f(\xi)|^2\,\mathrm d\xi .
$$
本章主要在 Schwartz 函数或 $L^2$ 输入上使用这个定义；后一情形允许此积分为无穷，不涉及一般分布的完备化。下文 $A\asymp B$ 表示二者可用正常数双向控制，而且常数不依赖于函数与频带编号。

**定理 12.1（二进块的 $L^2$ 平方刻度）。** 对每个实数 $s$，有
$$
\|f\|_{H^s}^2\asymp \sum_{j=0}^\infty 2^{2js}\|\Delta_j f\|_2^2 .
\tag{12.2}
$$
这在 $s=0$ 也不是逐项正交的等号，因为平滑的相邻频带重叠。

**证明。** 每个 $\xi$ 处非零权重 $b_j$ 相加为 $1$，非负且至多三项。由 Cauchy–Schwarz 和非负性，$1/3\le\sum_jb_j^2\le1$。对活跃的 $j\ge1$，$1+|\xi|^2$ 与 $2^{2j}$ 比值在固定正区间内；对 $j=0$ 也成立，因为 $1\le1+|\xi|^2\le5$。因此对任何固定实数 $s$，$2^{2js}$ 与 $(1+|\xi|^2)^s$ 在该块支撑内双向可比。把这个比较乘 $b_j^2$ 再求和，得到 $\sum_j2^{2js}b_j(\xi)^2\asymp(1+|\xi|^2)^s$。最后用 Plancherel 与非负级数的单调收敛把求和移到积分内，即得 (12.2)。证毕。

例如取 $\widehat a$ 光滑、支撑在 $|\xi|\le1/4$ 且不恒为零，设 $f_J(x)=e^{2\pi i2^J x_1}a(x)$。在空间域这只是给包络乘了一个振荡，$L^2$ 大小不变；但 $\widehat a$ 被平移到靠近 $2^J e_1$ 的小球，故 $\|f_J\|_{H^s}\asymp2^{Js}\|a\|_2$。这就是每条带分别乘上导数刻度 $2^{Js}$ 的原因。

## 12.3 单个频带不能变化得任意快

**命题 12.2（带限函数的 Bernstein 界）。** 设 $u\in L^2$，$\widehat u$ 支撑在 $|\xi|\le 2^{j+1}$，$j\ge0$。用光滑代表解释左侧时，对任意多重指标 $\alpha$，
$$
\|\partial^\alpha u\|_2\le C_\alpha\,2^{j|\alpha|}\|u\|_2,\qquad
\|\partial^\alpha u\|_\infty\le C_{\alpha,d}\,2^{j(|\alpha|+d/2)}\|u\|_2 .
\tag{12.3}
$$
若另有 $u\in L^p$，$1\le p\le\infty$，则 $\|\partial^\alpha u\|_p\le C_{\alpha,d}2^{j|\alpha|}\|u\|_p$。

**证明。** 第一条由 Plancherel 与支撑内 $(2\pi i\xi)^\alpha$ 的大小得出。要证第二条，带限使 $\widehat u$ 在有限体积集上有支撑，因此逆变换和它的各阶导数可用绝对积分；再用 Cauchy–Schwarz 得 $\|(2\pi i\xi)^\alpha\widehat u\|_1\le C_{\alpha,d}2^{j(|\alpha|+d/2)}\|\widehat u\|_2$。对 $L^p$ 界，取光滑紧支撑函数 $\theta$，使其在 $|\xi|\le2$ 上等于一。导数可写成 $u$ 与乘子 $(2\pi i\xi)^\alpha\theta(2^{-j}\xi)$ 的逆变换核的卷积。把该乘子看作固定 Schwartz 核的缩放，得到其 $L^1$ 范数为固定常数乘 $2^{j|\alpha|}$。卷积的 $L^1$–$L^p$ 界即可应用。证毕。

这里是**同一条频带**的估计，不是声称任意函数求导后都留在同样大小的 $L^p$ 球里。把 (12.2) 和 (12.3) 合用，才能在对频带求和之前决定该预留多少平滑度。

本章的二进平方和记录 $L^2$ 的 Sobolev 刻度。对 $1<p<\infty$ 的空间范数，分析各个环带和将环带重新合成的工具见[第三十一章定理 31.4](31_marcinkiewicz_multipliers_and_interval_projections.md)。它用[第三十章](30_mikhlin_multipliers_and_annular_kernel_bounds.md)的 Mikhlin 判据控制随机符号和，在所有整数尺度的齐次环带上给出 $L^p$ 平方估计。两章 Fourier 约定相差频率变量的固定缩放，使用时选定同一种频率刻度。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1（有界摆动如何压低高频）。** 设 $f$ 有界且全局满足 $|f(x)-f(y)|\le A|x-y|^\alpha$，其中 $0<\alpha\le1$。用卷积定义证明 $\|\Delta_jf\|_\infty\le C_\alpha A\,2^{-j\alpha}$ 对 $j\ge1$ 成立，指出用到的核的哪一项性质。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2（尺度与有界性）。** 取非零 Schwartz 函数 $a$，且 $\widehat a$ 支撑在 $1/2\le|\xi|\le2$。令 $u_j(x)=2^{j(d/2-s)}a(2^j x)$。证明 $\|u_j\|_{H^s}$ 在 $j\ge1$ 一致有界而若 $s<d/2$，$\|u_j\|_\infty$ 无界。说明这反例不处理 $s=d/2$ 的情况。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3（高频块的反向导数界）。** 对 $j\ge1$，证明 $\|\nabla\Delta_j f\|_2\ge 2\pi 2^{j-1}\|\Delta_j f\|_2$。在低频块 $j=0$ 上，为什么不存在与 $f$ 无关的正常数反向界？

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4（丢掉高频的误差速度）。** 若 $s>r$，证明 $\|f-S_Jf\|_{H^r}\le 2^{-J(s-r)}\|f\|_{H^s}$。用一个随 $J$ 平移的频率包说明 $J$ 的指数一般不能增加。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5（怎样从频带求得一个有界代表）。** 对 $s>d/2$、$f\in L^2$ 且 $\|f\|_{H^s}<\infty$，用 (12.2) 和 (12.3) 推出 $\|f\|_\infty\le C_{d,s}\|f\|_{H^s}$；说明这一步为何同时给出一个连续代表。

</div>
