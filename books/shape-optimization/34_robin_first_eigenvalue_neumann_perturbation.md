# 第三十四章　自由边界刚刚加上一点约束，最低频率由什么决定

零边界的 Dirichlet 膜在最边缘被完全固定，Neumann 膜却允许常位移，因此最低特征值恰是零。在两者之间，Robin 条件为边界上的位移额外收取一份能量，使这原本不花内部梯度能量的常模式开始抬升。第一阶抬升可以只由周长与面积估计；想知道振型对它做了怎样的自我调整，还需要解一个带常通量的 Neumann 问题。本章将这两份作用分别放进严格的参数展开。

## 34.1 从可变边界的 Rayleigh 商出发

设 $\Omega\subset\mathbb R^2$ 为有界连通 Lipschitz 开域，面积、周长分别为 $A,P$。在 $H^1(\Omega)$ 上给非负 Robin 参数 $\beta$ 定义
$$
\lambda_1(\beta)=\min_{u\ne0}
\frac{\int_\Omega|\nabla u|^2+\beta\int_{\partial\Omega}|u|^2}
{\int_\Omega |u|^2}.
\tag{34.1}
$$
边界积分用 Sobolev 迹理解。该二次型闭且有界下方，配合紧的 $H^1\to L^2$ 嵌入，有离散变分谱及最低值的极小者。对应弱方程为
$$
\int_\Omega\nabla u\cdot\nabla v+\beta\int_{\partial\Omega}uv
=\lambda\int_\Omega uv,\qquad v\in H^1(\Omega),
$$
在足够光滑处即 $-\Delta u=\lambda u,\ \partial_\nu u+\beta u=0$。这与[Robin 扭转载荷](30_robin_torsion_and_steklov_boundary_resolvent.md)使用相同的边界二次能量，但这里研究的是极小 Rayleigh 商，不是固定载荷的解积分。

$\beta=0$ 时，常函数给 $\lambda_1(0)=0$，且连通性保证零空间只有常函数；第二 Neumann 特征值严格正，由均值零空间的 Poincaré 不等式得到。对 $\beta\ge0$，用常函数一作试验，立刻给
$$
0\le\lambda_1(\beta)\le\beta P/A.
$$
上界告诉我们首值从零开始，但还没有说明原常模式在哪些位置应当稍微抬起或压低。

## 34.2 在均值零的空间解出小参数分支

令未知振型写成 $u=1+w$，其中 $w$ 的域内均值为零，使 $u$ 的积分恒为 $A$。弱方程取 $v=1$，便得到
$$
\lambda=\beta\left(\frac PA+\frac1A\int_{\partial\Omega}w\right).
\tag{34.2}
$$
对任何均值零的测试函数 $v$，再代入原弱方程：
$$
\int_\Omega\nabla w\cdot\nabla v+
\beta\int_{\partial\Omega}(1+w)v
-\lambda\int_\Omega wv=0 .
\tag{34.3}
$$
此时 (34.2) 已把 $\lambda$ 表成 $\beta,w$ 的函数。在 Banach 空间 $V=\{w\in H^1(\Omega):\int_\Omega w=0\}$ 中，(34.3) 左边定义一个到 $V^*$ 的光滑映射：所用积分、迹、有限乘积都是连续的。于 $(\beta,w)=(0,0)$，对 $w$ 的导数就是 $\int\nabla w\cdot\nabla v$ 的 Neumann 形式。它因均值零 Poincaré 不等式而强制，故由 Riesz 表示（也可用 Lax–Milgram）是 $V\to V^*$ 的同构。隐函数定理于是给出足够小的参数上唯一的光滑分支 $w(\beta)$，满足 $w(0)=0$。

这分支包含实际的最低特征值而不只是一个形式上的弱解。对 $\beta\ge0$，由 min–max 原理第二 Robin 特征值至少为第二 Neumann 特征值，后者严格正。与此同时常数试探使第一值趋零，而 (34.2) 的特征值分支也趋零。故充分小的正 $\beta$ 中只有第一值可能落到零附近，我们得到的正是这一值。均值一的归一化在小参分支中一直有效，无需事先用边界上的经典导数控制它。

## 34.3 第二阶是一个显式的内部能量

写 $w(\beta)=\beta w_1+O(\beta^2)$，其中余项在 $H^1$ 中估计。对 (34.3) 在 $\beta=0$ 处微分，并补回常数测试函数，可得
$$
\int_\Omega\nabla w_1\cdot\nabla v
=\frac PA\int_\Omega v-\int_{\partial\Omega}v
\qquad(v\in H^1(\Omega)),\qquad \int_\Omega w_1=0.
\tag{34.4}
$$
即 $-\Delta w_1=P/A$，外边界法向通量为 $-1$。兼容性恰是 $A(P/A)-P=0$，均值零固定了 Neumann 解的加常数自由度。令 $v=w_1$，得到 $\int_{\partial\Omega} w_1=-\int_\Omega|\nabla w_1|^2$。把它代回 (34.2)，且迹在 $H^1$ 连续，便有
$$
\lambda_1(\beta)=\frac PA\beta-
\frac{1}{A}\left(\int_\Omega|\nabla w_1|^2\right)\beta^2
+O(\beta^3)\qquad(\beta\downarrow0).
\tag{34.5}
$$
二阶系数严格为负：若梯度能量为零，均值零将使 $w_1=0$，但 (34.4) 取非零积分的内部测试函数便矛盾。这说明允许振型脱离原来的常函数，确能比常数试验的线性上界略省边界代价。

在圆盘 $B_R$ 上，(34.4) 的解是 $w_1=R/4-|x|^2/(2R)$，它有零均值、外法向导数负一，且 $-\Delta w_1=2/R$。其梯度能量除以面积为 $1/2$，故首值为 $2\beta/R-\beta^2/2+O(\beta^3)$。相同面积但边缘长得不同的区域首先在 $P/A$ 处出现差异；第二阶才真正计入内部如何调整。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 用弱方程分别取常数测试函数与均值零测试函数，推导 (34.2)、(34.3)，并求 $\lambda_1'(0+)$。为何必须对 $w$ 使用均值零条件？

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 对半径 $R$ 的圆盘，独立求 (34.4) 的径向解 $w_1$，计算梯度能量与面积之比并核对 (34.5) 的两项。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 对中心为原点的矩形 $(-a/2,a/2)\times(-b/2,b/2)$，求一个符合 (34.4) 的二次多项式，并算梯度能量除以面积。写出其 Robin 首值的二阶展开。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 将原域放大 $s>0$ 倍，通过 Rayleigh 商换元证明 $\lambda_1(\beta;s\Omega)=s^{-2}\lambda_1(s\beta;\Omega)$。再用 $w_1$ 的缩放解释 (34.5) 的二阶系数为什么不随整体尺度改变。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 证明 (34.5) 的二阶系数严格负，并说明为何足够小的正参数下不能仍把常数试验给出的 $\beta P/A$ 当作精确首值。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
