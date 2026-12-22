# 第四章　自由量子气体：把离散模式数成态密度

上一章每个模式的权重都可以算清楚，但一个大盒中的能量不是均匀排开的。动量格点在各个方向越排越密，能量却是动量长度的平方；所以一个能量间隔里可用的模式数，还要看它位于离原点多远的一层球壳。本章把这种计数写成可验证的和到积分极限，并用同一个态密度读出玻色气体和费米气体的压力。两类粒子在足够稀时都接近经典理想气体，第一项修正却往相反的方向走。

## 4.1　在周期盒里列出单粒子模式

取空间维数 $d\ge1$，以边长 $L>0$ 的周期盒为模型，体积 $V=L^d$。只考虑一种交换类型、没有内部简并、没有粒子相互作用。周期盒的傅里叶基是各方向波数为 $2\pi/L$ 整数倍的平面波；自由粒子的能量算子 $-\kappa\Delta$ 在该基中对角。记

$$
k_j=\frac{2\pi}{L}j,\qquad
\epsilon_j=\kappa |k_j|^2,\qquad
j\in\mathbb Z^d,\qquad \kappa=\frac{\hbar^2}{2m}>0 .
\tag{4.1}
$$

能量零点选为 $j=0$。记 $\sigma=+1$ 对应玻色、$\sigma=-1$ 对应费米。逆温度 $\beta>0$，化学势 $\mu$，逸度 $z=e^{\beta\mu}$。玻色取 $\mu<0$，费米允许任何有限的 $\mu$。沿用第三章的单模式公式，令

$$
n_\sigma(E)=\frac{1}{z^{-1}e^{\beta E}-\sigma},\qquad
\ell_\sigma(E)=-\sigma\log(1-\sigma z e^{-\beta E}).
\tag{4.2}
$$

前者是占据均值，后者是该模式对 $\log\Xi_\sigma$ 的贡献。对于固定 $L$，$\sum_j e^{-\beta\epsilon_j}<\infty$：各坐标方向是一维高斯级数的有限次乘积。费米的 $\ell_\sigma(E)$ 与 $n_\sigma(E)$ 都不超过 $z e^{-\beta E}$；玻色情形因为 $z<1$，两者都不超过 $z e^{-\beta E}/(1-z)$（可对 $-\log(1-x)$ 积分估计）。故

$$
\log\Xi_{\sigma,L}=\sum_j\ell_\sigma(\epsilon_j),\qquad
\mathbb E_{\sigma,L}N=\sum_j n_\sigma(\epsilon_j),\qquad
\mathbb E_{\sigma,L}E_{\mathrm{tot}}=\sum_j\epsilon_j n_\sigma(\epsilon_j)
\tag{4.3}
$$

都有限。第一式可先对有限模式集作乘积，再增大它来得到：有限粒子总数的每个占据配置最终都会进入求和，且权重非负。由对数和有限，该乘积归一化合法；对任意有限个模式取边缘时，把其余模式的配分因子约掉，仍得第三章的独立占据。反过来，这样的独立占据总均值有限，所以总粒子数几乎处处有限。$E_{\mathrm{tot}}$ 表示系统内所有粒子的能量，而 $E$ 仍表示单粒子能量。

## 4.2　态密度是一个积分换元

**引理 4.1（动量格点的体积平均）。** 若连续函数 $f:\mathbb R^d\to\mathbb R$ 满足 $|f(k)|\le C e^{-c|k|^2}$，其中 $C,c>0$，则
$$
\lim_{L\to\infty}\frac{1}{L^d}\sum_{j\in\mathbb Z^d} f(2\pi j/L)
=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}f(k)\,dk .
\tag{4.4}
$$

**证明。** 写 $\delta=2\pi/L$，左边乘 $(2\pi)^d$ 即格距 $\delta$ 的 Riemann 和。紧支撑连续函数的收敛是通常的 Riemann 和定理。为控制无穷远，给每个 $\delta j$ 配一个以它为中心、边长 $\delta$ 的立方体。若 $\delta\le1$，则立方体内 $|k-\delta j|\le\sqrt d/2$，从而 $|\delta j|^2\ge|k|^2/2-d/4$。因此 $\delta^d e^{-c|\delta j|^2}$ 由同一立方体上的 $\int e^{cd/4}e^{-c|k|^2/2}\,dk$ 控制。中心在半径 $R$ 之外的立方体都在半径 $R-\sqrt d/2$ 之外；独立于 $\delta$，这些项的和随 $R$ 趋于无穷而趋零。用一个紧支撑连续截断加上这个尾界，就得到 (4.4)。证毕。

在动量积分中取球坐标并换能量 $E=\kappa|k|^2$。若 $s=d/2$，对非负函数 $F$ 得

$$
\frac{1}{(2\pi)^d}\int_{\mathbb R^d}F(\kappa|k|^2)\,dk
=\int_0^\infty F(E)g_d(E)\,dE,\qquad
g_d(E)=\frac{(4\pi\kappa)^{-s}}{\Gamma(s)} E^{s-1}.
\tag{4.5}
$$

这里 $\Gamma(s)=\int_0^\infty t^{s-1}e^{-t}\,dt$。单位球面的面积 $2\pi^{d/2}/\Gamma(d/2)$ 来自对高斯积分既分坐标又用球坐标计算；再用 $|k|^{d-1}d|k|=E^{s-1}dE/(2\kappa^s)$ 即得常数。$g_d$ 是**单位体积的态密度**，不是单个粒子的能量概率密度。它告诉我们在哪些能量层有多少模式，还需乘各模式的平均占据，才得到对应的粒子数。

## 4.3　粒子密度、能量密度和压力

**定理 4.2（固定温度、化学势的热力学极限）。** 对上述合法参数，随 $L\to\infty$ 有
$$
\begin{aligned}
\rho_\sigma&=\lim_{L\to\infty}\frac{\mathbb E_{\sigma,L}N}{V}
             =\int_0^\infty g_d(E)n_\sigma(E)\,dE,\\
u_\sigma&=\lim_{L\to\infty}\frac{\mathbb E_{\sigma,L}E_{\mathrm{tot}}}{V}
             =\int_0^\infty E g_d(E)n_\sigma(E)\,dE,\\
P_\sigma&=\lim_{L\to\infty}\frac{\log\Xi_{\sigma,L}}{\beta V}
             =\frac1\beta\int_0^\infty g_d(E)\ell_\sigma(E)\,dE
             =\frac{2}{d}u_\sigma .
\end{aligned}
\tag{4.6}
$$

**证明。** 把 (4.3) 的三类和分别用 (4.4) 和 (4.5) 处理。固定 $\mu$ 时，各被积函数在 $k=0$ 连续，并有高斯尾；能量项的 $|k|^2$ 因子可以用稍慢的高斯尾控制。最后注意 $\ell_\sigma'(E)=-\beta n_\sigma(E)$。在 $\int E^{s-1}\ell_\sigma(E)\,dE$ 中分部积分，边界项 $E^s\ell_\sigma(E)$ 在零端与无穷端都消失，故
$\int E^{s-1}\ell_\sigma(E)\,dE=(\beta/s)\int E^s n_\sigma(E)\,dE$。代回得 $P_\sigma=u_\sigma/s$。证毕。

这里的压力也与等比扩大周期盒的定义一致。在固定 $\beta,\mu$ 下改变 $V$ 时，各能量 $\epsilon_j$ 按 $V^{-2/d}$ 缩放。逐项微分（对 $V$ 的任一紧正区间用高斯尾控制）得

$$
\frac1\beta\frac{\partial}{\partial V}\log\Xi_{\sigma,L}
=\frac{2}{d}\frac{\mathbb E_{\sigma,L}E_{\mathrm{tot}}}{V}.
$$

因而这两种压力读数不必在每个有限 $L$ 相等，但在上述热力学极限里确实相同。下一章会允许玻色化学势随盒子趋于零；那时不能直接用本章在**固定**合法参数上证明的 Riemann 和极限来丢掉最低模式。

## 4.4　稀薄时，哪一类气体的压力更小

定义热波长 $\lambda_\beta=\sqrt{4\pi\beta\kappa}$。在 $0<z<1$ 下，玻色与费米的 (4.2) 都可按 $z e^{-\beta E}$ 展开。利用
$\int g_d(E)e^{-r\beta E}\,dE=\lambda_\beta^{-d}r^{-s}$，得到

$$
\rho_\sigma\lambda_\beta^d
=\sum_{r=1}^\infty \frac{\sigma^{r-1}z^r}{r^s},\qquad
\beta P_\sigma\lambda_\beta^d
=\sum_{r=1}^\infty \frac{\sigma^{r-1}z^r}{r^{s+1}} .
\tag{4.7}
$$

两种展开都能与积分换序，因为绝对值的积分和被 $\sum_{r\ge1}z^r$ 控制。若是 $z\ge1$ 的费米气体，应回到 (4.6) 的积分，不用这条小逸度级数。

记 $r_0=\rho_\sigma\lambda_\beta^d$。由第一式 $r_0=z+\sigma z^2/2^s+O(z^3)$，故 $z=r_0-\sigma r_0^2/2^s+O(r_0^3)$。代入压力的一、二阶项即得

$$
\beta P_\sigma=\rho_\sigma\left(1-\frac{\sigma}{2^{s+1}}
\rho_\sigma\lambda_\beta^d+O((\rho_\sigma\lambda_\beta^d)^2)\right).
\tag{4.8}
$$

这里比较的是**相同的粒子密度和温度**。在稀薄极限，玻色的压力首项修正为负，费米为正；无相互作用的模型已有这个区别，不需要用两粒子之间的吸引力或排斥力来解释。

**例 4.3（三维自由气体）。** 此时 $g_3(E)=E^{1/2}/(4\pi^2\kappa^{3/2})$。低密度时两种气体的一阶压强都是 $\rho/\beta$，首个相对修正的绝对尺度为 $\rho\lambda_\beta^3/2^{5/2}$。在三维的连续计数里，能量越低态密度越小；下一章将把这种低能态数与玻色低能占据的发散放在一起比较。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（二维的化学势可以反解）。** 取 $d=2$。直接积分 (4.6) 中的粒子密度，写出玻色和费米气体在正密度 $\rho$ 下的逸度。固定 $\beta$ 时，二维玻色密度有无有限的饱和值？

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（各方向的动能尺度不同）。** 将色散关系改成 $E(k)=\sum_{i=1}^d\kappa_i k_i^2$，其中 $\kappa_i>0$。求替代 $\lambda_\beta^d$ 的体积尺度，写出新的态密度，并说明 $P_\sigma=2u_\sigma/d$ 是否仍成立。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（再看一阶密度修正）。** 按 $r_0=\rho_\sigma\lambda_\beta^d$ 展开无量纲压力 $\beta P_\sigma\lambda_\beta^d$ 到三次项，证明三次系数在两种统计中相同，求出这个系数。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（从占据涨落读出密度导数）。** 在 (4.6) 的合法参数域内证明 $\partial_\mu P_\sigma=\rho_\sigma$，且
$\partial_\mu\rho_\sigma=\beta\int_0^\infty g_d(E)n_\sigma(E)(1+\sigma n_\sigma(E))\,dE>0$。
特别说明为何可以在积分号内微分。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（固定密度的零温费米海）。** 对给定 $\rho>0$，设 $\mu_\beta$ 使费米密度为 $\rho$。证明每个 $\beta>0$ 这样的化学势唯一；令 $\beta\to\infty$，求 $\mu_\beta$ 与能量密度的极限。用费米动量半径 $k_{\mathrm F}$ 写答案，并解释非零温度的占据为何在极限中留下一个球。

</div>

**延伸阅读。** [David Tong 的量子气体讲义](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S3.html)从周期盒的模式说明态密度和自由气体的占据。本章将和到积分的尾部控制、固定密度的稀薄展开分开证明。
