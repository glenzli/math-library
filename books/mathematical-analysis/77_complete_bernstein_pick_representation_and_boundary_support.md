# 第七十七章　完全 Bernstein 函数的 Pick 刻画与边界测度

完全 Bernstein 函数具有 Pick 型解析刻画：它可延拓为割平面上的全纯函数，在正实轴取非负实值，且上半平面中的虚部非负。本章证明该刻画的充要性，并利用圆盘 Herglotz 表示、正实轴解析性及非负性恢复边界测度的支撑与加权积分条件，随后给出 Stieltjes 类的相应刻画。

## 77.1　有理核表示的全纯延拓

设 $\Omega=\mathbb C\setminus(-\infty,0]$，即删去非正实轴所得的连通开集。完全 Bernstein 函数的表示

$$
F(z)=a+bz+\int_{(0,\infty)}\frac{z}{z+s}\,d\rho(s)
$$

可在 $\Omega$ 中定义。对任意紧集 $K\subset\Omega$，存在 $C_K<\infty$ 使 $|z/(z+s)|\le C_K/(1+s)$ 对所有 $z\in K,s>0$ 成立。记 $R=\max_K|z|$，对 $s>2R+1$，由 $|z+s|\ge s-R>s/2$ 得 $|z/(z+s)|\le2R/s\le4R/(1+s)$，而在其余的有界 $s$ 区间上，因 $K$ 不与非正实轴相交，$|z+s|$ 在紧乘积上的最小值严格正。于是积分核在各紧集上具有统一可积支配函数，积分所得函数连续；对闭三角形及其内部紧含在 $\Omega$ 的情形，上述支配保证可交换测度积分与三角形围道积分（由有限加权条件可知 $\rho$ 是 $\sigma$-有限测度）。每个核全纯，围道积分为零，由 Morera 定理得到 $F$ 在 $\Omega$ 上全纯。该延拓在正实轴上取非负实值，并且对 $z=x+iy$，$y>0$，有

$$
\operatorname{Im}F(z)=by+\int_{(0,\infty)}\frac{sy}{|z+s|^2}\,d\rho(s)\ge0.
$$

因此它把上半平面映到闭上半平面。若不是常数，由非负调和函数的强极小值性质，这个虚部实际上在上半平面严格正。

## 77.2　上半平面的 Herglotz 表示

反向，设 $F$ 在 $\Omega$ 上解析、在正实轴非负且在上半平面虚部非负。考虑 Cayley 变换

$$
w=\frac{z-i}{z+i},\qquad z=i\frac{1+w}{1-w}.
$$

它将上半平面与单位圆盘相互映射。令 $p(w)=-i F(i(1+w)/(1-w))$，则 $\operatorname{Re}p(w)\ge0$。由《复分析》第22章定理22.1 的圆盘调和 Herglotz 表示及其后给出的全纯积分（取 $\operatorname{Re}p$ 的表示测度，虚部相差实常数），存在实数 $\gamma$ 和有限正圆周测度 $\sigma$，使

$$
p(w)=i\gamma+\int_{|\zeta|=1}\frac{\zeta+w}{\zeta-w}\,d\sigma(\zeta).
$$

其中 $\gamma=\operatorname{Im}p(0)$，圆周测度 $\sigma$ 由 $\operatorname{Re}p$ 唯一确定。圆周点 $\zeta=1$ 对应上半平面的无穷远点，该点的原子对应于 $bz$，其中 $b=\sigma(\{1\})\ge0$。其余点唯一写成 $\zeta=(u-i)/(u+i)$，$u\in\mathbb R$；通分化简得

$$
i\frac{\zeta+w}{\zeta-w}=\frac{1+uz}{u-z}.
$$

记 $\tau$ 为 $\sigma$ 除 $\zeta=1$ 外的部分经反 Cayley 变换推前到实轴的有限正测度，并取 $A=-\gamma$，可得

$$
F(z)=A+bz+\int_{\mathbb R}\frac{1+uz}{u-z}\,d\tau(u)
\qquad(\operatorname{Im}z>0).
$$

对固定上半平面点，该积分核在实 $u$ 上有界（在无穷远趋于 $z$，在有限处无极点）。其虚部为

$$
\operatorname{Im}F(x+iy)=by+\int_{\mathbb R}\frac{y(1+u^2)}{(u-x)^2+y^2}\,d\tau(u).
$$

这里 $\tau$ 为有限测度，未要求 $(1+u^2)d\tau$ 也有限。

## 77.3　正实轴解析性与边界测度支撑

由于 $F$ 在每个正实点附近解析且其值在正实轴为实数，$\operatorname{Im}F(x+iy)\to0$ 当 $y\downarrow0$，而且对任意固定正紧区间 $[c,d]$（$0<c<d$）一致成立。这可由 $F$ 在包含区间的一小段闭长方形上的一致连续性得出。因此

$$
\int_c^d\operatorname{Im}F(x+iy)\,dx\longrightarrow0.
$$

将虚部表示代入并应用 Tonelli 定理，得到所有 $y>0$ 下

$$
\int_c^d\operatorname{Im}F(x+iy)dx
\ge\int_{(c,d)}(1+u^2)
\left(\int_c^d\frac{y}{(u-x)^2+y^2}\,dx\right)d\tau(u).
$$

对于每个 $c<u<d$，内层积分为 $\arctan((d-u)/y)+\arctan((u-c)/y)$，随 $y\downarrow0$ 趋于 $\pi$。对 $y\downarrow0$ 取任意趋零的正数列并应用 Fatou 引理，得到

$$
0\ge\pi\int_{(c,d)}(1+u^2)\,d\tau(u).
$$

故 $\tau((c,d))=0$。选取可数个此类正区间覆盖 $(0,\infty)$，得 $\tau$ 支撑于 $(-\infty,0]$（即其正半轴质量为零）。仅由边界虚部几乎处处为零不足以推出相应边界测度为零。本证明利用正实轴邻域上的解析性使虚部在正紧区间上一致趋零，从而同时排除可能集中在 Lebesgue 零测集上的奇异部分。

## 77.4　由正实轴非负性恢复有理核表示

将 $\tau$ 在非正半轴上的质量用 $s=-u$ 推前为有限正测度 $\widetilde\tau$，支撑于 $[0,\infty)$。上半平面表示变为

$$
F(z)=A+bz+\int_{[0,\infty)}\frac{sz-1}{s+z}\,d\widetilde\tau(s).
$$

此式同样在每个实数 $t>0$ 成立：令 $z\to t$ 从上方靠近，在 $|z-t|<t/2$ 内由 $|z+s|\ge s+t/2$，以及 $|sz-1|\le(3t/2)s+1$，核在 $s\ge0$ 上一致有界，由有限测度的支配收敛即可。对 $0<t<1$ 作差，利用 $(sz-1)/(s+z)=s-(1+s^2)/(s+z)$ 的逐点恒等式（不分开积分可能不可积的两项），得到

$$
F(1)-F(t)-b(1-t)=
\int_{[0,\infty)}(1+s^2)
\left(\frac1{s+t}-\frac1{s+1}\right)d\widetilde\tau(s).
$$

右端非负并随 $t\downarrow0$ 单调增大，左端利用 $F(t)\ge0,b\ge0$ 由 $F(1)$ 控制。因此由单调收敛，在 $s=0$ 处差分核 $1/t-1$ 趋于正无穷，故 $\widetilde\tau(\{0\})=0$；在 $s>0$ 处取极限得到

$$
\int_{(0,\infty)}\frac{1+s^2}{s(1+s)}\,d\widetilde\tau(s)<\infty.
$$

又 $F(t)$ 在 $t>0$ 单调不减：对于 $t_2>t_1>0$，将上述差分恒等式应用于 $F(t_2)-F(t_1)$，得到非负漂移与非负积分之和。又 $0\le F(t)\le F(1)$ 对 $0<t\le1$ 成立，故有限极限 $a=F(0+)\ge0$ 存在。对任意 $t>0$ 与 $0<r<t$，有 $F(t)-F(r)-b(t-r)=\int(1+s^2)[(s+r)^{-1}-(s+t)^{-1}]d\widetilde\tau(s)$，令 $r\downarrow0$ 再应用单调收敛定理，得到任意 $t>0$ 下

$$
F(t)=a+bt+\int_{(0,\infty)}\frac{t}{t+s}\,d\rho(s),
\qquad d\rho(s)=\frac{1+s^2}{s}\,d\widetilde\tau(s).
$$

上述积分条件即为 $\int (1+s)^{-1}d\rho(s)<\infty$。因此 $F$ 的正实限制是完全 Bernstein 函数。综上，完全 Bernstein 性等价于在割平面 $\Omega$ 上解析、在正实轴实值非负以及在上半平面虚部非负。这是该函数类的 Pick 刻画。正实轴非负性不能省略：例如 $z-1$ 在上半平面虚部正，却在实 $0<t<1$ 上为负。

## 77.5　Stieltjes 函数的解析刻画

由第72章 Stieltjes 表示，$f(z)=a/z+b+\int(z+s)^{-1}d\mu(s)$ 可按同样方法解析延拓至 $\Omega$，并且在上半平面的虚部非正。反过来，设 $f$ 在 $\Omega$ 上解析、在正实轴非负，并且上半平面虚部非正。若 $f$ 是非负实常数（包括零），结论直接成立；否则，若虚部在上半平面某点达到零，则由强极大值原理其虚部恒零，再由开映射定理及恒等定理可知 $f$ 恒为实常数，矛盾。因此其虚部在上半平面严格负。又 $f$ 在正实轴实值，故 $f(\bar z)=\overline{f(z)}$ 由恒等定理成立，下半平面虚部严格正。在正实轴上，由解析性及正实轴上实值性，$f'(t)$ 为实数，且 $f'(t)=\lim_{y\downarrow0}\operatorname{Im}f(t+iy)/y\le0$。若存在 $t_0>0$ 使 $f(t_0)=0$，非负性和递减性会使它在 $[t_0,\infty)$ 上恒零，继而由恒等定理恒零，矛盾。因此 $f(t)>0$ 在正轴成立，而且整个割平面均无零点。

于是 $1/f$ 在 $\Omega$ 解析，对正实轴取正值且在上半平面虚部正，满足完全 Bernstein 的 Pick 刻画。由第75章倒数对偶，$f$ 是 Stieltjes 函数。故 Stieltjes 刻画对应于相反的上半平面虚部符号及同样的正实轴非负性条件。由 Pick 刻画还可说明完全 Bernstein 的复合：由 $F(\bar z)=\overline{F(z)}$ 及虚部严格符号，非恒定的完全 Bernstein 函数把上半平面映入上半平面、把下半平面映入下半平面，且在正轴严格为正，故与以此函数为内层的完全 Bernstein 函数在割平面上的复合具有同样的解析与虚部条件；内层为正的常数时结论亦成立，恒零时按 76.2 的连续延拓定义处理。

## 77.6 习题

<div data-mb-exercise="ch77-ex01">

**习题 77.1（全纯延拓及虚部符号）。** 严格证明完全 Bernstein 的积分核在割平面紧集上的可积主控和解析性，再计算其上半平面虚部，证明 Pick 刻画的必要方向。

</div>

<div data-mb-exercise="ch77-ex02">

**习题 77.2（Herglotz 变换与虚部）。** 从圆盘 Herglotz 表示导出 77.2 中上半平面表示，核对 $\zeta=1$ 对应项、核的代数变换及其虚部。

</div>

<div data-mb-exercise="ch77-ex03">

**习题 77.3（正半轴测度为零）。** 证明上半平面表示的 $\tau$ 不在正实轴上有质量。明确使用正实轴局部解析延拓、Tonelli 和 Fatou 的位置。

</div>

<div data-mb-exercise="ch77-ex04">

**习题 77.4（由边界测度恢复有理核）。** 把 77.3 获得的非正支撑测度写成 $\widetilde\tau$，由正实轴非负性推出其原点质量为零及加权积分条件，再导出完全 Bernstein 表示。

</div>

<div data-mb-exercise="ch77-ex05">

**习题 77.5（Stieltjes 的反向刻画）。** 用完全 Bernstein 的 Pick 刻画和倒数对偶证明 Stieltjes 函数的反向刻画。说明非零非常数函数为何在割平面无零点，并给出一个缺少正轴非负性时不成立的反例。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
