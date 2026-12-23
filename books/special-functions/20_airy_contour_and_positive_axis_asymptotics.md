# 第二十章　在 Airy 围道上，正轴的指数衰减怎样算出来

Bessel 振动在大正自变量处仍要来回变号。换成方程 $y''=xy$，右半轴的两种解可以一个增长、一个衰减。仅在原点解级数，哪条线性组合会一直衰到零并不明白。本章先选一条在复平面两端都收敛的路径来固定衰减解的归一化，再把积分搬到一个实鞍点旁，把指数、幂次和首个修正一起算出来。

## 20.1 两条射线固定那个解

设 $\Gamma$ 是从无穷远沿角 $-\pi/3$ 的射线走到 $0$，再沿角 $\pi/3$ 的射线走到无穷远的有向路径。定义
$$
\operatorname{Ai}(z)=\frac{1}{2\pi i}\int_\Gamma
    \exp(t^3/3-zt)\,dt,\qquad z\in\mathbb C .
$$
积分路径和归一化可用 [NIST DLMF 9.5](https://dlmf.nist.gov/9.5) 核对。

**命题 20.1（收敛、方程和竖线）。** $\operatorname{Ai}$ 是整函数，满足 $\operatorname{Ai}''(z)=z\operatorname{Ai}(z)$，在实轴上取实值。对任意 $x\in\mathbb R$ 和 $a>0$，有
$$
\operatorname{Ai}(x)=
\frac{e^{a^3/3-ax}}{2\pi}\int_{\mathbb R}
 e^{-as^2}e^{i[(a^2-x)s-s^3/3]}\,ds .
$$
在固定 $a$ 时，实导数可在该积分内对完整被积式求导，相当于多乘因子 $-(a+is)$。

**证明。** 在两条射线上写 $t=re^{\pm i\pi/3}$，指数实部是 $-r^3/3-\operatorname{Re}(zt)$。$z$ 在紧集内变化时，绝对值连同各阶导数的多项式因子都由常数乘 $r^k e^{-r^3/3+C r}$ 控制，可积。由复积分参数求导定理可逐阶导出 $(-t)^k$，故为整函数。方程两边之差是对 $(t^2-z)e^{t^3/3-zt}$ 积分，它是关于 $t$ 的全导数；两端指数趋于零，过原点的两段边界相消，得零。实 $x$ 时共轭会反转围道方向，也会使 $1/i$ 变号，故原值为实数。

对实 $x$，在高度 $\pm R$ 截断两条射线，连接到竖线 $\operatorname{Re}t=a$。水平连接线上 $\xi=\operatorname{Re}t$ 处在 $[a,R/\sqrt3]$（$R$ 充分大），指数实部为
$$
\xi^3/3-\xi R^2-x\xi\le-\xi(8R^2/9-|x|).
$$
因此连接段的积分趋零；同样的估计乘上一次 $t$ 也成立。指数函数全纯，Cauchy 定理把原积分换成向上的竖线积分。代入 $t=a+is$ 给上式。固定 $a$ 时 $e^{-as^2}$ 同时控住积分和局部 $x$ 导数，故可逐点求导；求导后再选方便的 $a$，不应先把选定的 $a(x)$ 当作固定常数来微分。

## 20.2 在正鞍点一侧，振荡只剩一个小修正

**定理 20.2（正实轴的两项展开）。** 当 $x\to+\infty$，令 $\zeta=2x^{3/2}/3$，则
$$
\begin{aligned}
\operatorname{Ai}(x)
 &=\frac{x^{-1/4}e^{-\zeta}}{2\sqrt\pi}
   \left(1-\frac{5}{48x^{3/2}}+O(x^{-3})\right),\\
\operatorname{Ai}'(x)
 &=-\frac{x^{1/4}e^{-\zeta}}{2\sqrt\pi}
   \left(1+\frac{7}{48x^{3/2}}+O(x^{-3})\right).
\end{aligned}
$$

**证明。** 令 $a=\sqrt x$，消去竖线相位的线性项，再令 $s=x^{-1/4}u,\ h=x^{-3/4}$。取实部后，第一式化为
$$
\operatorname{Ai}(x)=\frac{x^{-1/4}e^{-\zeta}}{2\pi}
 \int_{\mathbb R}e^{-u^2}\cos(hu^3/3)\,du .
$$
对余弦保留常数和二次项；全实轴上的四次余项界 $|\cos v-1+v^2/2|\le |v|^4/24$ 可乘高斯直接积分，故误差是 $O(h^4)$ 而不必截掉某段 $u$。利用 $\int e^{-u^2}du=\sqrt\pi$ 以及分部积分给出的 $\int u^6e^{-u^2}du=(15/8)\sqrt\pi$（积分皆遍实轴），二次项是 $-5h^2/48$。

按命题 20.1 的导数公式，积分因子先变成 $-(a+is)$，再选同一条竖线和同一换元。提取 $-a$ 后的实部为
$$
\cos(hu^3/3)+hu\sin(hu^3/3).
$$
第二项的主式是 $h^2u^4/3$，由 $|\sin v-v|\le |v|^3/6$ 得到可积的 $O(h^4)$ 余项。因 $\int u^4e^{-u^2}du=(3/4)\sqrt\pi$，它给 $+h^2/4$，同前项 $-5h^2/48$ 合并为 $+7h^2/48$。乘回尺度得到导数展开；没有微分上一式的渐近余项。

## 20.3 右半轴上，衰减的方向只有一个

**推论 20.3（实正性与衰减解的唯一方向）。** 对 $x\ge0$，$\operatorname{Ai}(x)>0$ 且 $\operatorname{Ai}'(x)<0$。实方程 $y''=xy$ 的解若在 $+\infty$ 趋零，就一定是 $\operatorname{Ai}$ 的常数倍。

**证明。** 渐近式给最终正性及 $\operatorname{Ai}\operatorname{Ai}'\to0$。假若某个 $x_0\ge0$ 为零点，对 $y=\operatorname{Ai}$ 积分
$$
(yy')'=y'^2+xy^2
$$
从 $x_0$ 到无穷远；左右端项都为零，右侧非负，只能 $y'$ 恒零，与最终非零矛盾。连续性给整个半轴正性。$y''=xy>0$ 对 $x>0$ 成立，$y'$ 严格增加且趋零，故连 $0$ 点在内皆负。

在 $x\ge1$ 上构造第二解
$$
Y(x)=\operatorname{Ai}(x)\int_1^x \operatorname{Ai}(u)^{-2}\,du .
$$
逐步求导，积分因子的一阶、二阶导项恰相消，得 $Y''=xY$；与 $\operatorname{Ai}$ 的 Wronskian $\operatorname{Ai}\,Y'-\operatorname{Ai}'Y=1$，故它们构成二阶方程的一组基。由渐近式，$\operatorname{Ai}(u)^{-2}\sim4\pi u^{1/2}e^{4u^{3/2}/3}$；对积分原函数和 $e^{4x^{3/2}/3}$ 用导数之比（两者都趋无穷），积分与后者的比趋于 $2\pi$。所以 $Y(x)\sim\sqrt\pi x^{-1/4}e^{2x^{3/2}/3}$，发散。任何趋零解在基中只能没有 $Y$ 分量，再由线性初值唯一性延伸即可。

## 习题

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 将整函数写成 $\operatorname{Ai}(x)=\sum_{n\ge0}a_nx^n$。从方程求递推关系，写到六次项，并解释为何所有次数模三余二的项都为零。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 由原来两条射线的积分，求 $\operatorname{Ai}(0),\operatorname{Ai}'(0)$ 的 Gamma 表达式。不必使用 Gamma 反射公式，但应核对两者的符号。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 用正鞍点后的实积分和 $1-v^2/2\le\cos v\le1$ 给出 $\operatorname{Ai}(x)$ 的一个显式双侧界。左侧界保证正值的范围是什么？它能否单独覆盖全部 $x\ge0$？

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 对导数展开提取前因子 $-x^{1/4}e^{-\zeta}/(2\sqrt\pi)$，用全轴 Taylor 余项界，给出括号中减去 $1+7/(48x^{3/2})$ 后的误差绝对值上界，写成常数乘 $x^{-3}$。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 证明 $\operatorname{Ai}'(x)/\operatorname{Ai}(x)=-\sqrt x-1/(4x)+O(x^{-5/2})$。为何不能只对第一条渐近式中未指定的 $O(x^{-3})$ 余项直接求导？

</div>

[本章习题解答](SOLUTIONS.md#第二十章)
