# 第五十六章　对数积分给尖角有理逼近的根指数下界

上章用分布在多个尺度上的因子构造根指数误差。是否可能设计更聪明的有理式，让绝对值的全区间逼近达到几何收敛？本章将尖角两侧的误差转化为同一个有理函数在 $x$ 与 $-x$ 处的比值：较小的逼近误差要求该比值跨越很大的乘法尺度，而固定次数的分子分母只能提供有限总量的对数变化。

## 56.1 将两侧误差变成一个有理函数比值

设 $r=p/q\in\mathcal R_N$，记 $\varepsilon=\||x|-r(x)\|_\infty$。若 $\varepsilon\ge1$，后面得到的下界已显然成立；若 $\varepsilon=0$，则多项式 $p-xq$ 在正半区间恒为零，而 $p+xq$ 在负半区间恒为零，推出 $xq$ 为零多项式，矛盾。因此只需考虑 $0<\varepsilon<1$。

令

$$
S(x)=\frac{r(x)-x}{r(x)+x}=\frac{p(x)-xq(x)}{p(x)+xq(x)}.
$$

两个多项式均不恒为零，否则 $r=\pm x$ 会在一端产生误差二。它们的次数都不超过 $N+1$。对 $\varepsilon\le x\le1$，有 $|r(x)-x|\le\varepsilon$ 及 $|r(x)+x|\ge2x-\varepsilon\ge x$，所以 $|S(x)|\le\varepsilon/x$。负侧却有 $|r(-x)+x|\ge x$、$|r(-x)-x|\le\varepsilon$，故 $|S(-x)|\ge x/\varepsilon$，在分母为零的孤立点按无穷理解。除去有限多个零极点以外，得到

$$
\left|\frac{S(x)}{S(-x)}\right|\le(\varepsilon/x)^2.
$$

取负对数，再按尺度测度 $dx/x$ 积分，

$$
-\int_\varepsilon^1\log\left|\frac{S(x)}{S(-x)}\right|\frac{dx}{x}
\ge 2\int_\varepsilon^1\log(x/\varepsilon)\frac{dx}{x}
=\log^2(1/\varepsilon).
$$

孤立零极点产生的对数奇性局部可积，不影响这一积分。与通常的 $dx$ 不同，$dx/x$ 把每个固定比例的尺度窗口都给予相同权重。

## 56.2 一个根至多贡献有限的对数变化

对任意非零复数 $\zeta$，由三角不等式及反三角不等式，

$$
\frac{|x-|\zeta||}{x+|\zeta|}
\le\left|\frac{x-\zeta}{x+\zeta}\right|
\le\frac{x+|\zeta|}{|x-|\zeta||}
$$

对正 $x$（排除孤立奇点）成立。因而

$$
\int_0^\infty
\left|\log\left|\frac{x-\zeta}{x+\zeta}\right|\right|\frac{dx}{x}
\le\int_0^\infty\log\frac{x+|\zeta|}{|x-|\zeta||}\frac{dx}{x}.
$$

通过 $x=|\zeta|t$，最后一个积分与归一化后的根大小无关。将 $t>1$ 一段用 $t=1/u$ 变换为 $0<u<1$，并在该区间展开

$$
\log\frac{1+t}{1-t}=2\sum_{j=0}^\infty\frac{t^{2j+1}}{2j+1}.
$$

各项非负，单调收敛给

$$
\int_0^\infty\log\frac{t+1}{|t-1|}\frac{dt}{t}
=4\sum_{j=0}^\infty\frac1{(2j+1)^2}=\frac{\pi^2}{2}.
$$

最后用经典 Basel 恒等式；若只需要较粗常数，也可直接用级数积分比较避免精确求和。对于零根 $\zeta=0$，相应比值恒为一，贡献为零。这个对数积分界同时适用于实根、复根以及重根（按重数分别记录）。

## 56.3 从总次数导出误差下界

将 $S$ 的分子与分母在复数域分解成一次因子。$S(x)/S(-x)$ 中非零常数因子相消，负号的模也均为一。故其模的对数是至多 $2(N+1)$ 个形如 $\log|(x-\zeta)/(x+\zeta)|$ 的项的带符号和，其中分子根贡献正号、分母根贡献负号，根均按重数计算。

每个这样的项在正半轴的绝对对数积分至多 $\pi^2/2$。因此

$$
-\int_\varepsilon^1\log\left|\frac{S(x)}{S(-x)}\right|\frac{dx}{x}
\le \pi^2(N+1).
$$

和 56.1 的下界合并，有 $\log^2(1/\varepsilon)\le\pi^2(N+1)$，所以

$$
\varepsilon\ge e^{-\pi\sqrt{N+1}}.
$$

此结论对任意在区间无极点且次数受控的允许有理函数成立，因此 $E_N$ 满足同样下界。证明没有要求逼近函数为偶函数，也不需要极点位于某条特定曲线，只需次数限制与真实误差界。

## 56.4 比较上下界

[上一章](55_newman_rational_approximation_to_absolute_value.md) 的显式构造给 $E_N\le C e^{-c\sqrt{N-1}}$ 对 $N\ge5$ 成立，而本章给 $E_N\ge e^{-\pi\sqrt{N+1}}$。因此当 $N$ 足够大时，$\log(1/E_N)$ 在常数倍 $\sqrt N$ 之间。

特别，如果声称存在与次数无关的正数 $C,\eta$ 使 $E_N\le Ce^{-\eta N}$ 对所有充分大 $N$ 成立，则取对数会要求 $\eta N-\log C\le\pi\sqrt{N+1}$，当 $N$ 趋无穷时不可能。这里确定的是对数误差的量级，而不是最佳根指数中的确切前导常数或乘法前因子；后者需要更精细的理论。

## 56.5 习题

<div data-mb-exercise="ch56-ex01">

从 $||x|-r(x)|\le\varepsilon$ 逐步推出 $|S(x)/S(-x)|\le(\varepsilon/x)^2$ 对 $\varepsilon\le x\le1$ 成立，说明孤立零点、极点的处理。

</div>

<div data-mb-exercise="ch56-ex02">

证明单根对数积分界中的尺度变换，并从非负幂级数计算归一化积分为 $\pi^2/2$。

</div>

<div data-mb-exercise="ch56-ex03">

如果不使用 Basel 的精确求和，证明单根对数积分至多八，并写出相应的较粗误差下界。

</div>

<div data-mb-exercise="ch56-ex04">

设允许的分子、分母次数分别不超过 $p,q$，而不要求相等。按本章证明求一个相应的下界，并解释为什么应该使用 $\max(p,q+1)$ 而非直接使用 $p+q$。

</div>

<div data-mb-exercise="ch56-ex05">

假设 $|x|$ 在 $[-1,1]$ 上的次数 $N$ 最佳有理误差不超过 $C e^{-\eta N}$，其中 $C,\eta>0$ 固定。由本章下界导出一个明确的矛盾，并说明为什么这不排斥 $C'e^{-c\sqrt N}$ 的上界。

</div>

[本章习题解答](SOLUTIONS.md#第五十六章)
