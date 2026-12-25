# 第一百零四章 实线 Airy 波的 Kato 平滑与移动观察线

周期 Airy 波的时空估计依赖整数共振，而实线传播的若干局部估计可以从色散关系本身的换元得到。特别是，在固定空间点观察整个时间过程，Airy 波的一阶空间导数具有精确平方可积恒等式。由此还能区分单值色散支与多值支的贡献，解释观察点移动如何改变平滑权重。

## 104.1 单调色散支上的时间 Plancherel

采用第96章的一维酉 Fourier 规范。设实色散函数 $\phi$ 在开区间 $I$ 上连续可微、严格单调、$\phi'(\xi)\ne0$。先取 $\widehat f$ 光滑紧支撑于 $I$，定义
$$
u(x,t)=\frac1{\sqrt{2\pi}}\int_I e^{ix\xi+it\phi(\xi)}\widehat f(\xi)d\xi.
$$
插入频率权 $|\phi'(\xi)|^{1/2}$，对固定 $x$ 换元 $\tau=\phi(\xi)$，记其反函数为 $\xi(\tau)$，则
$$
v(x,t)=\frac1{\sqrt{2\pi}}\int_{\phi(I)}
e^{it\tau}\frac{e^{ix\xi(\tau)}\widehat f(\xi(\tau))}
{|\phi'(\xi(\tau))|^{1/2}}d\tau.
$$
这里若 $\phi$ 递减，积分方向反转使 Jacobian 仍取绝对值。时间 Fourier 变换的 Plancherel 恒等式给
$$
\boxed{\int_{\mathbb R}|v(x,t)|^2dt=\int_I|\widehat f(\xi)|^2d\xi,\qquad x\in\mathbb R.}
$$
这不是整个时空的 $L^2$ 估计：进一步积分全部空间会使非零初值的左侧无穷。它是固定空间点的完整时间积分，且由相同常数对所有 $x$ 成立。

如果有有限多个区间 $I_j$，相互不交，$\phi$ 在各区间满足上述条件，先令 $\widehat f$ 紧支撑于这些区间之并。各支的时间 Fourier 变换 $h_{j,x}$ 在 $\phi(I_j)$ 外补零，整体为 $\sum_j h_{j,x}$。如果每个 $\tau$ 最多有 $N$ 个支像重叠，由 Cauchy–Schwarz，
$$
\left\|\sum_j h_{j,x}\right\|_2^2\le N\sum_j\|h_{j,x}\|_2^2
=N\|f\|_2^2.
$$
若支像互不重叠（零测集例外允许），则有原精确恒等式，不能平白多出分支数因子。上述估计还允许频率乘单位模的相位而不改变单支常数。

## 104.2 Airy 的精确平滑

实线 Airy 传播定义为
$$
V(t)f(x)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}
e^{ix\xi+it\xi^3}\widehat f(\xi)d\xi,
$$
满足 $\partial_t V+\partial_x^3V=0$，且 $L^2$ 酉。色散 $\phi(\xi)=\xi^3$ 系统性单调，在 $\xi=0$ 导数为零，分别在两个半轴上可用第一节，但两支的时间频率像恰分为正负半轴，彼此不重叠。因 $|\phi'(\xi)|^{1/2}=\sqrt3|\xi|$，而 $\partial_x$ 的乘子 $i\xi$ 与 $|\xi|$ 只差单位模相位（非零频率），得到
$$
\boxed{\|\partial_x V(t)f(x)\|_{L^2_t}^2=\tfrac13\|f\|_{L^2_x}^2.}
$$
先对 Fourier 支撑光滑紧致且避开零点的初值建立，随后该类在 $L^2$ 稠密，恒等式使各固定 $x$ 的导数时间迹有唯一的 $L^2_t$ 延拓，并且统一于所有 $x$。若原初值为 Schwartz，截去低高频恢复原来的 Fourier 解析表达（$\xi\widehat f$ 可积，逐点支配收敛），故抽象延拓和经典导数一致。对于一般 $L^2$ 初值，这句话特指经此延拓构造的时间迹，不声称在每个 $(x,t)$ 普通导数存在。

对 Schwartz $f$，还可直接在 $\tau=\xi^3$ 下写出时间 Fourier 变换
$$
\mathcal F_t[\partial_x V(t)f(x)](\tau)
=\frac{ie^{ix\xi}\widehat f(\xi)}{3\xi},\qquad \xi=\sqrt[3]{\tau}\ne0.
$$
虽然零频分母看似奇异，时间测度 $d\tau=3\xi^2d\xi$ 正好抵消平方分母。常数 $1/\sqrt3$ 在 $L^\infty_xL^2_t$ 中是精确的。

## 104.3 沿移动观察线改变群速权重

改在 $x=x_0+vt$ 处观察，则指数变成 $ix_0\xi+it(\xi^3+v\xi)$，即相位 $\phi_v(\xi)=\xi^3+v\xi$。定义频率乘子 $W_v$ 的符号为 $\sqrt{|3\xi^2+v|}$（这是沿观察线的色散导数平方根）。

若 $v\ge0$，$\phi_v$ 在全实轴严格递增，$v=0$ 时孤立临界点如前分割，故
$$
\|(W_v V(t)f)(x_0+vt)\|_{L_t^2}=\|f\|_2 .
$$
若 $v<0$，置 $a=\sqrt{-v/3}>0$。$\phi_v$ 的临界点为 $\pm a$，需要分成 $(-\infty,-a)$、$(-a,a)$、$(a,\infty)$ 三支，每个普通 $\tau$ 最多有三个反像，于是
$$
\|(W_v V(t)f)(x_0+vt)\|_{L_t^2}\le\sqrt3\|f\|_2 .
$$
这个常数可达到：$\phi_v$ 在 $-a$ 的极大值为 $2a^3$、在 $a$ 的极小值为 $-2a^3$。选非零 $h\in C_c^\infty((-2a^3,2a^3))$，并在三支逆像上令
$$
\widehat f(\xi)=e^{-ix_0\xi}|\phi_v'(\xi)|^{1/2}h(\phi_v(\xi)),
$$
在其余点置零。支撑避开临界点且紧致，三支各自的时间 Fourier 变换恰等于同一 $h$，于是左边为 $3\|h\|_2$，输入范数为 $\sqrt3\|h\|_2$，比值 $\sqrt3$。

因此运动导致的不同频率分支在同一时间频率重合时，固定观察点的能量可以发生叠加，不能仅依赖单支 Jacobian 就宣称精确等距。乘子中的临界点零权重也正是在保护时间换元的可积性。

## 104.4 与一维 Schrödinger 平滑的比较

对相位 $\phi(\xi)=\xi^2$，传播为第96章的 $U(t)$，两个半轴时间频率像都是 $(0,\infty)$。在单一符号频率支撑上，
$$
\||D_x|^{1/2}U(t)f(x)\|_{L_t^2}=\frac1{\sqrt2}\|f\|_2,
$$
因为 $|\phi'|^{1/2}=\sqrt2|\xi|^{1/2}$。当两支同时存在，第一节的 $\sqrt2$ 重叠因子给全频率上界
$$
\||D_x|^{1/2}U(t)f(x)\|_{L_t^2}\le\|f\|_2.
$$
在某固定 $x_0$，取 $\widehat f(\xi)=e^{-ix_0\xi}\sqrt{2|\xi|}\,h(\xi^2)$，其中 $h$ 光滑紧支撑于正半轴，两个半轴彼此同相贡献，故全频率常数一确为锐常数。Airy 最初的 $\xi^3$ 在全频率一一对应，而抛物线有两个反像，这就是两类常数不同的来源。

## 习题

<div data-mb-exercise="ch104-ex01">

在单调色散区间推导带导数平方根权的精确时间 Plancherel 式；证明有限重叠分支的上界。

</div>
<div data-mb-exercise="ch104-ex02">

推导实线 Airy 的精确 Kato 平滑常数，并说明零频及一般 $L^2$ 初值的时间迹如何处理。

</div>
<div data-mb-exercise="ch104-ex03">

求移动观察线 $\phi_v=\xi^3+v\xi$ 的临界点与三支重叠区间，证明其平滑估计并构造锐常数例。

</div>
<div data-mb-exercise="ch104-ex04">

证明一维 Schrödinger 在单侧和双侧频率支撑时的平滑常数，给出双侧常数锐性的同相例。

</div>
<div data-mb-exercise="ch104-ex05">

对一般严格单调幂色散 $\phi(\xi)=\xi^{2m+1}$（整数 $m\ge1$），求其精确平滑导数阶和常数。

</div>

[本章习题解答](SOLUTIONS.md#第一百零四章)
