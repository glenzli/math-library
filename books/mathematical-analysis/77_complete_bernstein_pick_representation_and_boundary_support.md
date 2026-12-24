# 第七十七章　完全 Bernstein 函数的 Pick 刻画与解析边界测度

上一章以实变量正积分证明完全 Bernstein 函数在多种运算下封闭。这些性质还有一个复分析视角：该类函数可以解析延拓到沿负实轴切开的复平面，且把上半平面映到闭上半平面。下一步的关键是证明这个几何性质反过来也足以恢复正积分表示。我们将从复分析中的圆盘 Herglotz 表示出发，用正实轴的解析性与非负性逐步确定边界测度的支撑和积分权重。

## 77.1 正积分给出的解析延拓

设 $\Omega=\mathbb C\setminus(-\infty,0]$，即删去负实轴和原点的连通开集。完全 Bernstein 函数的表示

$$
F(z)=a+bz+\int_{(0,\infty)}\frac{z}{z+s}\,d\rho(s)
$$

可在 $\Omega$ 上使用。对任意紧集 $K\subset\Omega$，存在 $C_K<\infty$ 使 $|z/(z+s)|\le C_K/(1+s)$ 对所有 $z\in K,s>0$ 成立。证明可先对充分大的 $s$ 使用 $|z+s|\ge s-\max_K|z|$，而对其余的有界 $s$ 区间，因 $K$ 不与负实轴相交，$|z+s|$ 在紧乘积上的最小值严格正。于是正积分在紧集上一致有可积主控，由积分的解析性判据（例如交换三角形围道积分，使用 Morera 定理）得到 $F$ 在 $\Omega$ 上解析。它对正实数取非负实值，并且对 $z=x+iy$，$y>0$，有

$$
\operatorname{Im}F(z)=by+\int_{(0,\infty)}\frac{sy}{|z+s|^2}\,d\rho(s)\ge0.
$$

因此它把上半平面映到闭上半平面。若不是常数，由非负调和函数的强极小值性质，这个虚部实际上在上半平面严格正。

## 77.2 从圆盘到上半平面的 Herglotz 表示

反设 $F$ 在 $\Omega$ 上解析、在正实轴非负且在上半平面虚部非负。考虑 Cayley 变换

$$
w=\frac{z-i}{z+i},\qquad z=i\frac{1+w}{1-w}.
$$

它将上半平面与单位圆盘相互映射。令 $p(w)=-i F(i(1+w)/(1-w))$，则 $\operatorname{Re}p(w)\ge0$。由《复分析》第22章的圆盘 Herglotz 定理，存在实数 $\gamma$ 和有限正圆周测度 $\sigma$，使

$$
p(w)=i\gamma+\int_{|\zeta|=1}\frac{\zeta+w}{\zeta-w}\,d\sigma(\zeta).
$$

此公式由非负调和实部的 Poisson 积分表示得到，虚部只差一个常数。圆周点 $\zeta=1$ 对应上半平面的无穷远点，其原子给出 $bz$，其中 $b=\sigma(\{1\})\ge0$。其余点唯一写成 $\zeta=(u-i)/(u+i)$，$u\in\mathbb R$；直接代数计算得

$$
i\frac{\zeta+w}{\zeta-w}=\frac{1+uz}{u-z}.
$$

记 $\tau$ 为 $\sigma$ 除 $\zeta=1$ 外的部分经反 Cayley 变换推到实轴的有限正测度，并取 $A=-\gamma$，可得

$$
F(z)=A+bz+\int_{\mathbb R}\frac{1+uz}{u-z}\,d\tau(u)
\qquad(\operatorname{Im}z>0).
$$

对固定上半平面点，该积分核在实 $u$ 上有界（在无穷远趋于 $z$，在有限处无极点）。其虚部为

$$
\operatorname{Im}F(x+iy)=by+\int_{\mathbb R}\frac{y(1+u^2)}{(u-x)^2+y^2}\,d\tau(u).
$$

这里 $\tau$ 为有限测度，并不先假设 $(1+u^2)d\tau$ 也有限。

## 77.3 正实轴解析性排除正支撑

由于 $F$ 在每个正实点附近解析且其值在正实轴为实数，$\operatorname{Im}F(x+iy)\to0$ 当 $y\downarrow0$，而且对任意固定正紧区间 $[c,d]$（$0<c<d$）一致成立。这可由 $F$ 在包含区间的一小段闭长方形上的一致连续性得出。因此

$$
\int_c^d\operatorname{Im}F(x+iy)\,dx\longrightarrow0.
$$

将上节虚部表示代入，使用正性和 Tonelli，得到所有 $y>0$ 下

$$
\int_c^d\operatorname{Im}F(x+iy)dx
\ge\int_{(c,d)}(1+u^2)
\left(\int_c^d\frac{y}{(u-x)^2+y^2}\,dx\right)d\tau(u).
$$

对于每个 $c<u<d$，内层积分为 $\arctan((d-u)/y)+\arctan((u-c)/y)$，随 $y\downarrow0$ 趋于 $\pi$。Fatou 引理给出

$$
0\ge\pi\int_{(c,d)}(1+u^2)\,d\tau(u).
$$

故 $\tau((c,d))=0$。用可数个这类正区间覆盖 $(0,\infty)$，得 $\tau$ 支撑于 $(-\infty,0]$（即其正半轴质量为零）。这一结论不是单纯知道边界虚部几乎处处为零即可推出的；这里使用了正实轴附近的解析延拓，获得了区间上的一致趋零，避免遗漏集中在零 Lebesgue 测度集上的奇异质量。

## 77.4 非负性确定完全 Bernstein 表示

将 $\tau$ 在非正半轴上的质量用 $s=-u$ 推前为有限正测度 $\widetilde\tau$，支撑于 $[0,\infty)$。上半平面表示变为

$$
F(z)=A+bz+\int_{[0,\infty)}\frac{sz-1}{s+z}\,d\widetilde\tau(s).
$$

此式同样在每个实数 $t>0$ 成立：令 $z\to t$ 从上方靠近，核在 $s\ge0$ 上局部一致有界（既可使用大 $s$ 的界，也可使用 $|z+s|\ge s+t/2$），由有限测度的支配收敛即可。对 $0<t<1$ 相减得到

$$
F(1)-F(t)-b(1-t)=
\int_{[0,\infty)}(1+s^2)
\left(\frac1{s+t}-\frac1{s+1}\right)d\widetilde\tau(s).
$$

右端非负并随 $t\downarrow0$ 单调增大，左端由 $F(t)\ge0,b\ge0$ 被 $F(1)$ 控制。因此单调收敛定理给出 $\widetilde\tau(\{0\})=0$，且

$$
\int_{(0,\infty)}\frac{1+s^2}{s(1+s)}\,d\widetilde\tau(s)<\infty.
$$

又 $F(t)$ 在 $t>0$ 单调不减：对于 $t_2>t_1>0$，将上面的差分计算用于 $F(t_2)-F(t_1)$，得到非负漂移与非负积分之和。因此 $a=F(0+)$ 存在且 $a\ge0$。让差分式的较小参数趋零，再次使用单调收敛定理，得到任意 $t>0$ 下

$$
F(t)=a+bt+\int_{(0,\infty)}\frac{t}{t+s}\,d\rho(s),
\qquad d\rho(s)=\frac{1+s^2}{s}\,d\widetilde\tau(s).
$$

前面的积分条件恰是 $\int (1+s)^{-1}d\rho(s)<\infty$。因此 $F$ 的正实限制是完全 Bernstein 函数。综上，完全 Bernstein 性等价于在割平面 $\Omega$ 上解析、在正实轴实值非负以及在上半平面虚部非负。这是该函数类的 Pick 刻画。非负性若被删除，仅有上半平面映射性质不足够：例如 $z-1$ 在上半平面虚部正，却在实 $0<t<1$ 上为负。

## 77.5 类比的 Stieltjes 刻画

由第72章 Stieltjes 表示，$f(z)=a/z+b+\int(z+s)^{-1}d\mu(s)$ 可同样解析延拓到 $\Omega$，并且在上半平面的虚部非正。反过来，设 $f$ 在 $\Omega$ 上解析、在正实轴非负，并且上半平面虚部非正。若 $f$ 是实非负常数，结论直接成立；否则由强极大值性质，其虚部在上半平面严格负。又 $f$ 在正实轴实值，故 $f(\bar z)=\overline{f(z)}$ 由恒等定理成立，下半平面虚部严格正。在正实轴上，由解析性及实值性，$f'(t)=\lim_{y\downarrow0}\operatorname{Im}f(t+iy)/y\le0$。如果它在某点取零，非负性和递减性会使它在此后的正实区间恒零，继而由恒等定理恒零，矛盾。因此 $f(t)>0$ 在正轴成立，而且整个割平面均无零点。

于是 $1/f$ 在 $\Omega$ 解析，对正实轴取正值且在上半平面虚部正，满足完全 Bernstein 的 Pick 刻画。由第75章倒数对偶，$f$ 是 Stieltjes 函数。故 Stieltjes 刻画只需把虚部的符号反转，同时保持正轴非负性。由这一视角也能重新理解完全 Bernstein 的复合：非恒定的完全 Bernstein 函数把上半平面映入上半平面、把下半平面映入下半平面且把正轴映入正轴，故在割平面上其复合定义良好，并保持上述条件。

## 77.6 习题

<div data-mb-exercise="ch77-ex01">

严格证明完全 Bernstein 的积分核在割平面紧集上的可积主控和解析性，再计算其上半平面虚部，证明 Pick 刻画的必要方向。

</div>

<div data-mb-exercise="ch77-ex02">

从圆盘 Herglotz 表示导出 77.2 中上半平面表示，核对 $\zeta=1$ 对应项、核的代数变换及其虚部。

</div>

<div data-mb-exercise="ch77-ex03">

证明上半平面表示的 $\tau$ 不在正实轴上有质量。明确使用正实轴局部解析延拓、Tonelli 和 Fatou 的位置。

</div>

<div data-mb-exercise="ch77-ex04">

把 77.3 获得的非正支撑测度写成 $\widetilde\tau$，由正实轴非负性推出其原点质量为零及加权积分条件，再导出完全 Bernstein 表示。

</div>

<div data-mb-exercise="ch77-ex05">

用完全 Bernstein 的 Pick 刻画和倒数对偶证明 Stieltjes 函数的反向刻画。说明非零非常数函数为何在割平面无零点，并给出一个缺少正轴非负性时不成立的反例。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
