# 第十五章　热迹渐近与 Tauberian Weyl 律

热迹把每个特征值 $\lambda$ 用 $e^{-t\lambda}$ 加权；当 $t$ 很小，高频模态也开始参与，却并没有一条清楚的截止线。Weyl 计数问的是阈值以下到底有多少个模态，两者一个平滑、一个跳跃，不能简单地把指数权重当成指示函数。本章证明，只要谱重数非负，短时热迹的幂次和系数就足以确定计数主项。关键是先把热迹的多个不同时间变成同一个紧区间上的矩，再用多项式把硬阈值夹住。

## 15.1　正谱测度的 Laplace 变换与 Tauberian 定理

设 $\mu$ 是 $[0,\infty)$ 上的非负局部有限测度，记
$$
N(R)=\mu([0,R]),\qquad Z(t)=\int_{[0,\infty)}e^{-t\lambda}\,d\mu(\lambda),\quad t>0.
$$
假设 $Z(t)$ 对所有正 $t$ 有限。离散谱中，$\mu$ 在每个特征值放入等于重数的质量，$Z$ 就是热迹。允许零特征值，但它只有有限质量。

**定理 15.1。** 给定 $\alpha>0,A>0$，有等价关系
$$
Z(t)\sim A\,t^{-\alpha}\quad(t\downarrow0)
\quad\Longleftrightarrow\quad
N(R)\sim \frac{A}{\Gamma(\alpha+1)}R^\alpha\quad(R\to\infty).
$$

**证明。** 先从计数推热迹。用 $e^{-t\lambda}=\int_\lambda^\infty t e^{-t s}\,ds$ 及 Tonelli 公式，
$$
t^\alpha Z(t)=\int_0^\infty e^{-x}\,t^\alpha N(x/t)\,dx.
$$
若 $N(R)\sim C R^\alpha$，则被积表达式逐点趋于 $e^{-x}C x^\alpha$；又由局部有限性和该渐近式，$N(R)\le K(1+R^\alpha)$ 对所有 $R\ge0$ 成立。对 $0<t\le1$，有可积上界 $K e^{-x}(1+x^\alpha)$。支配收敛给 $t^\alpha Z(t)\to C\Gamma(\alpha+1)$。

现在反过来假设热迹渐近式。把谱轴缩到尺度 $R$，定义 $\mu_R(B)=R^{-\alpha}\mu(RB)$。它一般不是有限测度，于是先乘权重 $e^{-x}$，再以 $y=e^{-x}$ 推到紧区间 $[0,1]$，所得有限测度记为 $\nu_R$。对整数 $k\ge0$，
$$
\int_0^1 y^k\,d\nu_R(y)
=R^{-\alpha}Z((k+1)/R)\longrightarrow \frac{A}{(k+1)^\alpha}.
$$
这些极限是一个具体测度的矩：将
$$
d\mu_\infty(x)=\frac{A}{\Gamma(\alpha)}x^{\alpha-1}\,dx
$$
同样乘 $e^{-x}$ 并推到 $[0,1]$，得到 $\nu_\infty$。换元 $(k+1)x=s$ 即验证矩式。$k=0$ 的矩有界，所以全部 $\nu_R$（当 $R$ 充分大）质量统一有界。多项式在 $[0,1]$ 一致逼近连续函数，因而所有连续测试函数的积分都收敛到 $\nu_\infty$ 的积分。

要取出的计数是 $R^{-\alpha}N(R)=\mu_R([0,1])$，在 $y$ 坐标中正是 $\int_{[e^{-1},1]}y^{-1}\,d\nu_R(y)$。这个有界测试函数只在 $y=e^{-1}$ 跳跃；用跨过该点的小区间内线性过渡的连续函数从上、下夹住它，积分差可以任意小，因为 $\nu_\infty$ 在该点没有原子。于是计数极限为
$$
\mu_\infty([0,1])
=\frac{A}{\alpha\,\Gamma(\alpha)}
=\frac{A}{\Gamma(\alpha+1)},
$$
最后一步由 Gamma 积分分部积分得到。$\square$

非负性在两处起作用：局部计数可以由积分表示；连续上、下夹逼能传给积分。若允许信号正负抵消，知道指数扫描不够直接控制硬阈值。这一定理只传送主项，不承诺把热迹的每个小量都逐项传给计数。

## 15.2　由几何热迹得到 Weyl 主项

**推论 15.2。** 设 $d\ge1$。若一个 $d$ 维闭流形上已经得到
$$
Z(t)\sim \frac{\operatorname{Vol}(M)}{(4\pi t)^{d/2}},
$$
则 Laplace 计数满足
$$
N(R)\sim \frac{\operatorname{Vol}(M)}{(4\pi)^{d/2}\Gamma(1+d/2)}R^{d/2}.
$$

**证明。** 对 $d\ge1$，定理 15.1 可用于非负 Laplace 谱，取 $\alpha=d/2,\ A=\operatorname{Vol}(M)/(4\pi)^{d/2}$。例如第 9 章的平直环面热迹满足此前提；此处不把给定的短时主项当成已经对任意闭流形证明。$\square$

## 15.3　习题

<div data-mb-exercise="ch15-ex01">

**1.** 谱为 $1,2,3,\ldots$，每项重数一。直接计算 $Z(t)$，应用定理推出计数主项，并说明添上一项重数七的零特征值会改变什么。

</div>

<div data-mb-exercise="ch15-ex02">

**2.** 谱为 $1^2,2^2,3^2,\ldots$。从精确计数求热迹主项，并把同一极限看成一个 Riemann 和核对。

</div>

<div data-mb-exercise="ch15-ex03">

**3.** 两个系统的热迹主项分别为 $A_1t^{-\alpha_1}$、$A_2t^{-\alpha_2}$，都满足定理假设。合并两套谱后，$\alpha_1>\alpha_2$ 与 $\alpha_1=\alpha_2$ 时的计数主项分别是什么？

</div>

<div data-mb-exercise="ch15-ex04">

**4.** 两个二维平直环面若完整谱相同，证明它们面积相同。若只知一者的 $tZ(t)\to 3/(4\pi)$，写出这块环面的面积及 $N(R)/R$ 的极限。

</div>

<div data-mb-exercise="ch15-ex05">

**5.** 取非离散正测度 $d\mu(x)=x(2+\sin x)\,dx$。计算 $N(R)$，求 $Z(t)$ 的主项，并解释振荡项为何不改变主项。

</div>

[查看本章题解](SOLUTIONS.md#第十五章)
