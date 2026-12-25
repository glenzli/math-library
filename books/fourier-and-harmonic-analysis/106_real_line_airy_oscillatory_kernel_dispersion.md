# 第一百零六章 实线 Airy 的三次振荡核和色散衰减

第104、105章通过频率换元与迟后预解得到了实线 Airy 波的局部时间平滑。另一种基本控制是固定时刻的空间扩散：将 Airy 传播看作振荡积分，证明它把可积初值变成振幅随时间衰减的有界函数。由于三次相位在某些位置会产生驻点，需要对振荡核给出统一于空间变量的估计。

## 106.1 二阶相位的振荡积分界

设实函数 $\varphi\in C^2([a,b])$ 且 $|\varphi''(x)|\ge\lambda>0$。连通性使 $\varphi''$ 符号固定，故 $\varphi'$ 严格单调，斜率绝对值至少 $\lambda$。设 $h=\sqrt{\lambda}$，将区间分为 $|\varphi'|\le h$ 和其补。前者长度至多 $2h/\lambda=2/\sqrt\lambda$，所以它的振荡积分绝对值不超过此长度。

后者至多由两个区间组成。在其任一区间 $[c,d]$，$\varphi'$ 不为零、单调且绝对值至少 $h$。利用 $e^{i\varphi}=(e^{i\varphi})'/(i\varphi')$，分部积分给
$$
\left|\int_c^d e^{i\varphi(x)}dx\right|
\le \frac2h+\int_c^d\frac{|\varphi''(x)|}{|\varphi'(x)|^2}dx .
$$
因为同符号的 $\varphi'$ 单调，$1/\varphi'$ 在该区间亦单调且绝对值不超过 $1/h$，最后积分就是其总变差，至多 $1/h$。若某开区间的端点在切分边界，可从内部取极限。合并两类区域得到
$$
\boxed{\left|\int_a^b e^{i\varphi(x)}dx\right|\le 8\lambda^{-1/2}.}
$$
这是常数非最优的二阶 van der Corput 估计。它取决于下界而不依赖积分区间长度，也不要求相位一阶导数始终非零。

## 106.2 三次相位的统一界及振荡核定义

先考虑无量纲相位 $\varphi_\eta(u)=u^3+\eta u$，其中 $\eta\in\mathbb R$。对称截断积分 $\int_{-R}^{R}e^{i\varphi_\eta(u)}du$，在 $|u|\le1$ 部分绝对值至多二，在两个外半轴上因 $|\varphi_\eta''(u)|=6|u|\ge6$，第一节分别给 $8/\sqrt6$。所以对所有 $R>0,\eta\in\mathbb R$，
$$
\left|\int_{-R}^R e^{i(u^3+\eta u)}du\right|\le C_0,\qquad C_0=2+16/\sqrt6.
$$
对于每个固定 $\eta$，无穷端充分远时 $\varphi_\eta'(u)=3u^2+\eta$ 为正且绝对值按 $u^2$ 增长。对两条尾部分别分部积分，边界项趋零且
$$
\int_A^\infty\frac{6|u|}{|3u^2+\eta|^2}du=O_\eta(A^{-2})
$$
（负半轴相同），故截断积分确实收敛为条件收敛的振荡积分。尾部估计还在 $\eta$ 的每个有界集合上一致成立，所以极限关于 $\eta$ 连续。前面的 $C_0$ 是在所有 $\eta$ 上的统一上界。

采用第96章酉 Fourier 规范，传播 $V(t)$ 的卷积核定义为
$$
K_t(x)=\frac1{2\pi}\lim_{R\to\infty}\int_{-R}^R e^{ix\xi+it\xi^3}d\xi,\qquad t\ne0.
$$
当 $t>0$ 换元 $u=t^{1/3}\xi$；当 $t<0$ 可先用 $\xi\mapsto-\xi$ 使相位对应正时间并反转 $x$。故
$$
K_t(x)=|t|^{-1/3}K_1(\operatorname{sgn}(t)x|t|^{-1/3}),
\qquad
\|K_t\|_\infty\le C_A|t|^{-1/3},\quad C_A=C_0/(2\pi).
$$
它在空间上连续有界，但原定义的频率积分未绝对收敛，不能把此核直接当作由绝对 Fourier 积分得到的有界函数。

## 106.3 卷积表示与色散估计

对 Schwartz $f$，把截断核 $K_{t,R}$ 与 $f$ 卷积。频率有限且 $f$ 可积，Fubini 合法，得
$$
K_{t,R}*f(x)=\frac1{\sqrt{2\pi}}\int_{-R}^R
e^{ix\xi+it\xi^3}\widehat f(\xi)d\xi .
$$
右边因 $\widehat f\in L^1$ 逐点趋 $V(t)f(x)$。由上一节同样适用于截断积分的统一界 $|K_{t,R}(y)|\le C_A|t|^{-1/3}$，左边由支配收敛趋 $K_t*f(x)$。故
$$
V(t)f=K_t*f,\quad
\boxed{\|V(t)f\|_\infty\le C_A|t|^{-1/3}\|f\|_1}.
$$
它在 $L^1$ 上定义有界卷积延拓；与酉 $L^2$ 传播在 $L^1\cap L^2$ 上相容，可用同时在两范数中收敛的 Schwartz 逼近并比较几乎处处极限证明。

另一方面 $\|V(t)f\|_2=\|f\|_2$ 由 Fourier 乘子模为一得到。由 Riesz–Thorin 插值，对 $2\le r\le\infty$，写 $r'$ 为共轭指数，取从 $L^2\to L^2$ 到 $L^1\to L^\infty$ 的参数 $\theta=1-2/r$，得到
$$
\boxed{\|V(t)f\|_r\le C_A^{1-2/r}|t|^{-\gamma}\|f\|_{r'},\qquad
\gamma=\tfrac13(1-2/r).}
$$
这条色散插值将在下一章用于时间分数积分；对于 $r=\infty$，时间奇性指数也只有 $1/3$。

## 106.4 原点核值与衰减幂的锐性

原点的无量纲核有非零的精确值。由对称性及 $v=u^3$，
$$
K_1(0)=\frac1\pi\int_0^\infty\cos(u^3)du
=\frac1{3\pi}\int_0^\infty v^{-2/3}\cos v\,dv .
$$
计算后一个条件收敛积分：加阻尼 $e^{-\epsilon v}$，由 Gamma Laplace 公式（复参数在右半平面，由正实轴解析延拓）得
$$
\int_0^\infty v^{-2/3}e^{-\epsilon v+iv}dv
=\Gamma(1/3)(\epsilon-i)^{-1/3}.
$$
令 $\epsilon\downarrow0$。从 $A>0$ 至无穷端，用分部积分对 $v^{-2/3}e^{-\epsilon v}$ 的单调性得振荡尾界至多 $2A^{-2/3}$，统一于 $\epsilon\ge0$；有限区间上的支配收敛合法，故 Abel 极限与原条件积分相同。取实部，
$$
K_1(0)=\frac{\Gamma(1/3)\cos(\pi/6)}{3\pi}>0 .
$$
于是 $|K_t(0)|=|t|^{-1/3}K_1(0)$。对 $L^1$ 范数一的光滑非负近似单位 $f_\delta$，由核的空间连续性，$(K_t*f_\delta)(0)\to K_t(0)$。因此 $V(t):L^1\to L^\infty$ 的算子范数至少为该点值（卷积为连续函数，点值下界也为本质一致范数下界）。联合上界，时间衰减幂 $1/3$ 是精确尺度，不能以固定常数将其改为不同幂并在所有 $t\ne0$ 成立。

## 习题

<div data-mb-exercise="ch106-ex01">

证明二阶 van der Corput 估计，解释一阶导数小的区间长度和其余区间的分部积分界。

</div>
<div data-mb-exercise="ch106-ex02">

对三次相位证明截断积分的统一界和每个固定参数时的条件收敛，并推导时间核缩放。

</div>
<div data-mb-exercise="ch106-ex03">

在 Schwartz 函数上证明真实传播与振荡核卷积一致，得到 $L^1\to L^\infty$ 色散估计。

</div>
<div data-mb-exercise="ch106-ex04">

结合 $L^2$ 酉性与色散界，用插值求 $L^{r'}\to L^r$ 估计的时间幂，核对 $r=6$ 与 $r=4$。

</div>
<div data-mb-exercise="ch106-ex05">

用 Gamma Abel 积分求 $K_1(0)$，说明阻尼极限可与条件积分识别，并证明时间衰减幂的锐性。

</div>

[本章习题解答](SOLUTIONS.md#第一百零六章)
