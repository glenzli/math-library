# 第二十四章　指定平面终点和升高量，为什么最短路不会绕过一整圈

若终点在垂直轴上，上一章说最短路的平面投影是圆的单圈。若平面终点不再回到原点，就要在两端固定的曲线上留出指定的有向面积。变分方程很快给出圆弧，但圆弧可以多绕圈，单靠方程解不出哪一条真正最短。本章先证明最短者存在，然后用一个保持面积的一阶变分排除超过整圈的轨道，最后用单调方程选唯一的圆弧。这个顺序正是“解出了测地线”和“算出了距离”之间的差别。

## 24.1　从水平端点问题到平面变分

从原点出发，要到 $(q,z)$，等价于找平面曲线 $p(0)=0,p(1)=q$，满足 $\mathcal A(p)=z$，长度最小。把每条曲线用恒速重排后，面积不变且 $\frac12\int_0^1|\dot p|^2dt$ 等于长度平方的一半；未重排时，Cauchy–Schwarz 给这个能量不小于长度平方的一半。故可最小化能量
$$
\mathcal E(p)=\frac12\int_0^1|\dot p|^2dt
\quad\text{且}\quad
\mathcal A(p)=\frac12\int_0^1 Jp\cdot\dot p\,dt=z .
$$
可行路径由水平直线加平面闭圈给出。一个能量有界的极小化列在 $H^1$ 中有界，并由端点和 Cauchy–Schwarz 给出统一有界、等度连续，故可抽到一致收敛且导数弱收敛的子列。面积积分中的一个因子由一致收敛而强收敛，另一个弱收敛，所以面积约束保留；能量弱下半连续，最小值取得。这也补上了把路径形式写出来之前所需的存在性。

除平凡端点 $(0,0)$ 外，极小者 $p$ 非常值。对端点为零的变分 $w$，分部积分得
$$
D\mathcal A(p)[w]=-\int_0^1 J\dot p\cdot w\,dt .
$$
此泛函不恒零，否则 $\dot p=0$。故 Lagrange 乘子法给实数 $\theta$，使 $D\mathcal E=\theta D\mathcal A$，即弱方程 $\ddot p=\theta J\dot p$。它的解光滑、速度恒长 $v$。若 $\theta=0$ 是直线；若 $\theta\ne0$ 是圆弧，$\theta$ 为区间 $[0,1]$ 内的总有向转角。

## 24.2　用二阶变分排除过长的圆弧

**命题 24.1（任何非平凡最短弧的转角至多一整圈）。** 对上一节的极小者，$|\theta|\le2\pi$。

**证明。** 若 $D\mathcal A(p)[w]=0$，用一个面积导数不为零的端点固定方向修正，以隐函数定理使 $p+\varepsilon w+O(\varepsilon^2)$ 的面积严格等于 $z$。能量沿该族的二阶导数就等于 $\mathcal E-\theta\mathcal A$ 的二阶型
$$
Q_\theta(w)=\int_0^1\left(|\dot w|^2-\theta Jw\cdot\dot w\right)dt .
\tag{24.1}
$$
极小要求此值非负。若 $|\theta|>2\pi$，取端点为零的闭圈
$w_0(t)=(\cos 2\pi t-1,\operatorname{sgn}(\theta)\sin 2\pi t)$。在实二维空间 $\operatorname{span}\{w_0,Jw_0\}$ 内，任一非零 $w=aw_0+bJw_0$ 都是同向的圆的缩放加旋转，故
$$
\int|\dot w|^2=4\pi^2(a^2+b^2),\qquad
\int Jw\cdot\dot w=2\pi\,\operatorname{sgn}(\theta)(a^2+b^2).
$$
在这个二维空间可以挑一个非零向量使单个线性条件 $D\mathcal A(p)[w]=0$ 成立。对它 $Q_\theta(w)=2\pi(2\pi-|\theta|)(a^2+b^2)<0$，矛盾。故达到最短所用的圆弧不会绕过一整圈。证毕。

## 24.3　用一个无量纲方程读出偏轴距离

令 $r=|q|>0$。当 $\theta\ne0$，将平面看成复平面，若初速度为 $v e^{\mathrm i\beta}$，积分给
$$
p(t)=v e^{\mathrm i\beta}\frac{e^{\mathrm i\theta t}-1}{\mathrm i\theta},\qquad
r=\frac{2v|\sin(\theta/2)|}{|\theta|},\qquad
z=\frac{v^2(\theta-\sin\theta)}{2\theta^2}.
\tag{24.2}
$$
面积式可由 $\operatorname{Im}(\overline p\,\dot p)=v^2(1-\cos(\theta t))/\theta$ 直接积分。对 $\theta=0$，连续极限给直线、$z=0$。偏轴时 $r>0$ 排除了 $|\theta|=2\pi$，所以设
$$
\frac{z}{r^2}=F(\theta),\qquad
F(\theta)=\frac{\theta-\sin\theta}{4(1-\cos\theta)},\quad
F(0)=0,\quad -2\pi<\theta<2\pi.
\tag{24.3}
$$
消去 $v$ 得到这条方程。它把高度按横向位移的平方归一化，恰与上一章的伸缩律一致。

**定理 24.2（偏轴唯一最短弧与割点）。** 对每个 $r>0$ 与实数 $z$，(24.3) 在 $(-2\pi,2\pi)$ 恰有一解，且
$$
d_{\rm CC}(0,(q,z))=\frac{r|\theta|}{2|\sin(\theta/2)|}
$$
在 $\theta=0$ 时按极限取 $r$。恒速最短参数化唯一。除原点外，原点的割点集合恰是竖直轴。

**证明。** $F$ 为奇函数，$F(\theta)=\theta/12+O(\theta^3)$ 近零，靠近 $2\pi$ 时趋正无穷。对 $0<\theta<2\pi$，求导后分子的符号由
$$
2(1-\cos\theta)-\theta\sin\theta
=2\sin(\theta/2)\,[2\sin(\theta/2)-\theta\cos(\theta/2)]
$$
决定。在 $0<\theta<\pi$ 由 $\tan(\theta/2)>\theta/2$ 得严格为正；到 $\pi$ 仍为正，往后 $\cos(\theta/2)<0$，也为正。故 $F$ 一一取遍实数。前两节证明了极小者存在且只能用这一范围内的转角。由 (24.2) 的第一个式子，终点与转角确定唯一初速度，于是最短参数化和长度都确定。若转角为零，恒速直线给唯一解。

从原点发出的非直线圆弧，未闭合时每段前缀都是刚才已经鉴定的唯一最短弧；正好完成一整圈时到达非零竖直轴，上一章说明此刻仍最短，却有许多选择。再延长便有总转角大于一整圈，不能再最短。直线前缀始终最短而无这种截止。按最短线上首次不能继续保持全局最短的位置定义割点，正好得到非零竖直轴。证毕。

进一步的 Heisenberg 测地线与热核分析可参照 [Beals、Gaveau 与 Greiner 原文](https://www.sciencedirect.com/science/article/pii/S0021782400001690)；比较精确系数时要先统一接触形式中竖直坐标的倍数。

## 习题

<div data-mb-exercise="ch24-ex01" data-mb-answer="ch24-ex01-answer">

**练习 24.1。** 对平面终点距离 $r>0$，若所需高度 $z=\pi r^2/8$，求唯一最短圆弧的转角和长度，并用半圆面积直接核对升高量。

</div>

<div data-mb-exercise="ch24-ex02" data-mb-answer="ch24-ex02-answer">

**练习 24.2。** 当 $r>0$ 固定且 $z/r^2\to0$ 时，将最短长度展开到第一个有 $z$ 的修正项。说明为何没有带符号的一次项。

</div>

<div data-mb-exercise="ch24-ex03" data-mb-answer="ch24-ex03-answer">

**练习 24.3。** 给定任意两点 $(p,w),(q,z)$，写出化为原点出发问题后的平面位移与高度。再对 $(1,0,0)$ 和 $(0,1,0)$ 判断最短弧的转角符号。

</div>

<div data-mb-exercise="ch24-ex04" data-mb-answer="ch24-ex04-answer">

**练习 24.4。** 在转角恰为一整圈且 $z>0$ 的情形，说明变更初速度方位能产生多少条不同的最短路径；核对它们的速度大小与 (23.4) 的关系。

</div>

<div data-mb-exercise="ch24-ex05" data-mb-answer="ch24-ex05-answer">

**练习 24.5。** 写出反射 $(x,y,z)\mapsto(x,-y,-z)$ 对水平条件、长度、面积和转角的影响。用它核对 (24.3) 的奇对称与距离对 $z$ 的偶对称。

</div>
