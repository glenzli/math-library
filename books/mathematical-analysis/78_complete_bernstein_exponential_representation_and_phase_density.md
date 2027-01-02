# 第七十八章　完全 Bernstein 函数的指数表示与相位密度

非零完全 Bernstein 函数在割平面上具有主值全纯对数，且其对数在上半平面的虚部介于零与 $\pi$ 之间。本章利用该有界性证明 Herglotz 边界测度绝对连续，并推出由正归一化常数及取值于 $[0,1]$ 的相位密度唯一确定的指数积分表示。

## 78.1　主值全纯对数

记割平面 $\Omega=\mathbb C\setminus(-\infty,0]$。设 $F\ne0$ 为完全 Bernstein 函数，在正实轴上 $F(t)>0$。第77章说明它解析延拓到 $\Omega$，并在上半平面的虚部非负。若 $F$ 非恒定，由开映射定理（或非负调和虚部的强极小值性质），上半平面内虚部严格正；又由于正轴上取实值，恒等定理给 $F(\bar z)=\overline{F(z)}$，故下半平面虚部严格负。加上正轴上严格正，说明 $F(\Omega)\subset\Omega$。若 $F$ 是非零非负常数，同样满足该包含关系。

因此主值对数 $H(z)=\log F(z)$ 在 $\Omega$ 上解析，正轴取实值；对上半平面 $z=x+iy$，

$$
0\le\operatorname{Im}H(z)<\pi.
$$

$H$ 在正实轴上的值可能为负，故不必是完全 Bernstein 函数。以下仅利用上半平面中其虚部的非负性和有界性。

## 78.2　有界虚部与边界测度的绝对连续性

对 $H$ 应用 77.2 的上半平面 Herglotz 表示（该表示只需上半平面虚部非负，而不要求正实轴函数值非负），得到

$$
H(z)=A+bz+\int_{\mathbb R}\frac{1+uz}{u-z}\,d\tau(u),\qquad
b\ge0,\quad \tau\ge0,\quad \tau(\mathbb R)<\infty.
$$

它的虚部为

$$
\operatorname{Im}H(x+iy)=by+\int_{\mathbb R}\frac{y(1+u^2)}{(u-x)^2+y^2}d\tau(u).
$$

右端两项均非负；由于左端不超过 $\pi$，让 $y\to\infty$ 得 $b=0$。定义局部有限的正 Borel 测度 $d\sigma(u)=(1+u^2)d\tau(u)$，其在实线上为 $\sigma$-有限测度。以下证明 $\sigma$ 不超过 Lebesgue 测度。取任意非负连续紧支撑函数 $\varphi$，由 Tonelli 定理，

$$
\pi\int_\mathbb R\varphi(x)dx
\ge\int_\mathbb R\varphi(x)\operatorname{Im}H(x+iy)dx
=\int_\mathbb R\left[\int_\mathbb R \frac{y\varphi(x)}{(x-u)^2+y^2}dx\right]d\sigma(u).
$$

对每个固定 $u$，内层积分使用 $x=u+yv$，得到 $\int_\mathbb R \varphi(u+yv)/(1+v^2)dv\to\pi\varphi(u)$，其中极限由支配收敛定理得到。Fatou 引理于是给 $\int\varphi\,d\sigma\le\int\varphi\,dx$。两者均为实线上的局部有限正则 Borel 测度。对紧集 $C$，取 $0\le\varphi_\varepsilon\le1$ 连续紧支撑、在 $C$ 上恒一且支撑在距 $C$ 不超过 $\varepsilon$ 的集合中（如 $(1-d(x,C)/\varepsilon)_+$），则 $\sigma(C)\le\int\varphi_\varepsilon\,d\sigma\le\int\varphi_\varepsilon\,dx\le |\{d(x,C)\le\varepsilon\}|$。令 $\varepsilon\downarrow0$，由 Lebesgue 测度在有界集上的从上连续性得到 $\sigma(C)\le |C|$。再用 $\sigma$ 的内正则性，所得不等式推广至任意 Borel 集，即 $\sigma\le dx$。故由 Radon–Nikodym 定理存在可测密度 $\eta(u)$，

$$
d\sigma(u)=\eta(u)du,\qquad 0\le\eta(u)\le1\quad\text{几乎处处}.
$$

另外 $H$ 在正实轴邻域解析且正实轴上的虚部为零；第77章 77.3 使用同样的 Tonelli 和 Fatou 计算说明 $\tau$ 在正半轴没有质量，故 $\eta(u)=0$ 对几乎所有 $u>0$ 成立。原点亦无原子，因为 $\sigma$ 已绝对连续。因此有界虚部直接推出 Herglotz 边界测度绝对连续，无需预设边界值的光滑性。

## 78.3　指数积分表示的充要性

令 $\xi(s)=\eta(-s)$ 对 $s>0$，选择满足 $0\le\xi(s)\le1$ 的可测版本。由于 $d\tau(u)=\eta(u)/(1+u^2)\,du$ 且其正半轴及原点质量为零，上半平面中的 $H(z)$ 可以改写成

$$
H(z)=A+\int_0^\infty\frac{sz-1}{(s+z)(1+s^2)}\,\xi(s)ds.
$$

该式在 $z=1$ 处亦成立：由上半平面趋近该点，应用支配收敛定理，也可由第77章的核连续性论证。将 $H(z)$ 与 $H(1)$ 相减，计算两积分核之差，

$$
\frac{sz-1}{(s+z)(1+s^2)}-\frac{s-1}{(s+1)(1+s^2)}
=\frac1{s+1}-\frac1{s+z}.
$$

故得到

$$
\boxed{F(z)=F(1)\exp\left(\int_0^\infty
\left[\frac1{s+1}-\frac1{s+z}\right]\xi(s)ds\right).}
$$

积分在割平面上绝对且局部一致收敛：在 $s$ 的有界区间内，由于 $z$ 属于割平面的固定紧集，分母一致远离零，积分核有统一上界；在无穷处，利用差分式 $(z-1)/[(s+1)(s+z)]$ 可得一致 $O(s^{-2})$ 的界。由解析性及恒等定理，该公式不仅在上半平面成立，也在整个 $\Omega$ 成立。这称为非零完全 Bernstein 函数的指数表示。

反向，给定任意 $c>0$ 及可测 $\xi:(0,\infty)\to[0,1]$，用指数表示式（将归一化常数取为 $c$）定义 $F$。记 $J(z)$ 为指数中的积分加 $\log c$，由上述可积支配与解析性判据，$J$ 及 $F=e^J$ 在割平面上全纯，正实轴上 $J$ 取实值，故 $F(t)>0$。若 $z=x+iy$、$y>0$，指数中对数的虚部满足

$$
0\le\int_0^\infty\frac{y}{|s+z|^2}\xi(s)ds
\le\int_0^\infty\frac{y}{(s+x)^2+y^2}ds
=\frac\pi2-\arctan(x/y)=\arg z.
$$

其中 $\arg z\in(0,\pi)$。由 $0\le\operatorname{Im}J(z)\le\arg z<\pi$，可知 $\operatorname{Im}F(z)=e^{\operatorname{Re}J(z)}\sin(\operatorname{Im}J(z))\ge0$，故根据第77章的 Pick 刻画，$F$ 是完全 Bernstein 函数。取 $z=1$ 即得 $F(1)=c$。因此指数表示在上述正性与密度约束下是充要条件。

![上半平面点的主辐角与完全 Bernstein 函数值的允许相位扇区](figures/78_complete_bernstein_phase_sector.svg)

**图 78.1**　由指数表示得到 $0\le\arg F(z)\le\arg z$（$\operatorname{Im}z>0$）。图中取 $z=e^{2\pi i/3}$；例 $F(z)=\sqrt z$ 的相位为 $\pi/3$，对应常数密度 $1/2$（见习题 78.5）。浅色区域只示意辐角范围，不限制一般完全 Bernstein 函数值的模长。

## 78.4　相位密度的唯一性

由圆盘 Herglotz 定理，具有非负虚部的解析函数的上半平面表示参数 $A,b,\tau$ 唯一（参见第77章变换回圆盘后正测度与虚部常数的唯一性）。我们已经证明其密度 $\xi$ 由 $\tau$ 在几乎处处相等的意义下唯一确定。因此每个非零完全 Bernstein 函数确定一个正值 $F(1)$ 和一个在 Lebesgue 几乎处处相等意义下唯一的 $[0,1]$ 值相位密度。反向所定义的指数函数，其主值对数就是积分中的指数加 $\log c$，因为在上半平面其虚部处于 $[0,\pi)$，在下半平面取相反号且正轴实值；由此确定主值对数分支。具体地，对给定的 $\xi$，令 $\eta(u)=\xi(-u)$（$u<0$）且在 $u\ge0$ 处取零，定义 $\tau$ 的密度为 $\eta(u)/(1+u^2)$；它是有限正测度。将 78.3 的差分核恒等式反向使用，即把 $J$ 写成上半平面 Herglotz 形式，漂移项为零，实常数由 $J(1)=\log c$ 确定。因此任何两个给出同一 $F$ 的密度均给出同一主值对数的 Herglotz 表示，由唯一性在 Lebesgue 几乎处处意义下相等。

下一章将利用负实轴的辐角边界极限恢复相位密度，并将其用于乘幂、对偶和比值封闭性的分析。本章的存在唯一性结论由正测度表示建立，不假设 $F$ 具有沿负轴的连续边界值。

## 78.5 习题

<div data-mb-exercise="ch78-ex01">

**习题 78.1（主值对数的解析性）。** 证明非零完全 Bernstein 函数在整个割平面取值仍在割平面内，因而主值对数解析并且上半平面的虚部在 $[0,\pi]$ 内。

</div>

<div data-mb-exercise="ch78-ex02">

**习题 78.2（有界虚部与绝对连续性）。** 对 $\operatorname{Im}H\in[0,\pi]$ 的 Herglotz 表示，证明线性漂移项为零，且测度 $(1+u^2)d\tau(u)$ 不超过 Lebesgue 测度。说明 Tonelli 和 Fatou 的使用位置。

</div>

<div data-mb-exercise="ch78-ex03">

**习题 78.3（指数表示的差分核）。** 由相位测度绝对连续且在正半轴无质量推出指数积分表示，严格核对差分核及积分收敛性。

</div>

<div data-mb-exercise="ch78-ex04">

**习题 78.4（指数表示的充分性）。** 给定任意 $c>0,0\le\xi\le1$ 的可测密度，证明指数式定义完全 Bernstein 函数。直接计算其虚部相位的上界。

</div>

<div data-mb-exercise="ch78-ex05">

**习题 78.5（常数相位密度及唯一性）。** 给定归一化常数 $c=F(1)>0$，分别取 $\xi\equiv0$、$\xi\equiv1$、$\xi\equiv\alpha$（$0<\alpha<1$），求指数式对应的函数，并说明为何这些常数密度独一无二。

</div>

[本章习题解答](SOLUTIONS.md#第七十八章)
