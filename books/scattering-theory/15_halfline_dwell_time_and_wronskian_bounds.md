# 第十五章　延迟是负的，是否意味着波在势区待了负时间

在半线上，一个波包可能比自由反射更早回到同一个探头。这个「更早」是与某个自由参考的时间质心比较，并不是说波在一段区域内待了负时间。这里直接对定态方程按波数求导，把非负的区间停留量与上章的相位延迟连在一起。两者之间差一个绕不开的边界干涉项，连自由波也有这个项。

## 15.1　把区间内强度按入射流归一

取[第十四章](14_reflection_phase_and_wavepacket_time_centroids.md)的单位 $\hbar=2m=1$，实势 $V$ 有界且支撑在 $[0,R_0]$；原点 Dirichlet。$R\ge R_0$ 是能覆盖整片势的观察半径，与上章探头的位置不必相同。入射幅度为一的散射解在自由区为
$$
\psi(x,k)=e^{-ikx}-e^{2i\delta(k)}e^{ikx}
=-2i e^{i\delta(k)}\sin(kx+\delta(k)).
$$
令 $u(x,k)=\psi(x,k)/(-2i e^{i\delta(k)})$。它在自由区等于实函数 $\sin(kx+\delta(k))$，实势和初值唯一性使它在全半线为实。原点有 $u(0,k)=0$。在所用单位下，概率流为 $2\operatorname{Im}(\bar\psi\,\partial_x\psi)$，入射平面波的流量绝对值是 $2k$。以它而不是入射、反射相抵后的净流量来归一，定义区间停留量
$$
\mathcal D_R(k)=\frac{\int_0^R|\psi(x,k)|^2\,dx}{2k}
=\frac2k\int_0^R u(x,k)^2\,dx\ge0 .
\tag{15.1}
$$
这是一个定态强度除以入射流的量；不必假定存在给每个量子个体分配的经典停留时钟。

## 15.2　对波数微分，把内部积分变成边界值

**定理 15.1（停留量、参照程与边界干涉）。** 对 $k>0$、$\Theta=kR+\delta(k)$，有
$$
\begin{aligned}
R+\delta'(k)
 &=2\int_0^R u(x,k)^2\,dx+\frac{\sin(2\Theta)}{2k},\\
\tau(k^2)=\frac{\delta'(k)}k
 &=\mathcal D_R(k)-\frac R k+\frac{\sin(2\Theta)}{2k^2}.
\end{aligned}
\tag{15.2}
$$
特别地，
$$
\delta'(k)\ge -R+\frac{\sin(2\Theta)}{2k},
\qquad
\tau(k^2)\ge -\frac R k-\frac1{2k^2}.
\tag{15.3}
$$

**证明。** 写 $\dot u=\partial_k u$，将 $-u''+Vu=k^2u$ 对 $k$ 微分（双撇号为对 $x$ 的导数）。因 $V$ 与 $k$ 无关，在几乎处处有
$$
\partial_x W(u,\dot u)=-2k u^2,
\qquad W(u,\dot u)=u\,\partial_x\dot u-(\partial_xu)\dot u.
$$
这也适用于有跳跃的有界分段势：$u$ 及一阶导数连续，微分方程在积分意义下成立。解对 $k$ 的光滑性来自[第八章](08_jost_wronskian_and_bound_state_poles.md)的有限区间方程与正实轴非零的相位归一。原点的 $u,\dot u$ 均为零，故 $W(0)=0$。在 $x=R$，有
$$
u=\sin\Theta,\quad u'=k\cos\Theta,\quad
\dot u=(R+\delta')\cos\Theta,\quad
\partial_x\dot u=\cos\Theta-k(R+\delta')\sin\Theta.
$$
代入得到 $W(R)=\frac12\sin(2\Theta)-k(R+\delta')$，与 $-2k\int_0^R u^2$ 相等给出第一式；除以 $k$ 并代 (15.1) 即得第二式。停留量的非负性先给 (15.3) 较精确的含相位界，再用 $\sin(2\Theta)\ge-1$ 给粗界。

这是一条定态波动不等式，不从中推出「第一个非零信号」的传播信息。与探头相关的实际质心比较仍须按上章积分能量权重。如果换一个更大的 $R$，新增的自由区强度、自由参照程和端点干涉项相互抵消，不改变 (15.2) 的左侧。

## 15.3　减去自由停留量以后，通常还剩一个正弦差

自由 Dirichlet 半线的 $\delta=0$、$u(x,k)=\sin(kx)$，所以
$$
\mathcal D_R^0(k)=\frac Rk-\frac{\sin(2kR)}{2k^2}.
$$
因此更准确的比较写成
$$
\tau(k^2)=\mathcal D_R(k)-\mathcal D_R^0(k)
+\frac{\sin(2kR+2\delta(k))-\sin(2kR)}{2k^2}.
\tag{15.4}
$$
式末的正弦差来自入射波和反射波重叠处的强度，并不是从 Jost 归一中随手加的常数。最大偏差不超过 $1/k^2$，但在低能时尤其不能因此忽略它。

作为时间基准的例子，将理想反射壁由 $0$ 移到 $a>0$（这是另一条半线的 Dirichlet 边界，不是把原算子改成一个有界势）。在 $x\ge a$，反射系数变成 $-e^{-2ika}$，故与原自由壁相比 $\delta=-ka$、$\tau=-a/k$。它仅说明往返路程少了 $2a$，没有负的区间停留量；真实可及区间是 $[a,R]$，在其上积分的强度依然非负。

## 习题

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 对自由 Dirichlet 半线，在任意 $k>0,R>0$ 上直接积分 $\sin^2(kx)$，再代入 (15.2)，核对相对延迟为零。为什么不能把自由停留量机械取成 $R/k$？

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 反射壁位于 $a>0$，沿用正文与原点自由壁比较的参考。对 $R>a$ 算出实际区间的 $\mathcal D_{[a,R]}$，写出与 (15.2) 同形式的等式并核对负延迟的数值。

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 若原点边界改成 $u'(0)=\gamma u(0)$（$\gamma>0$ 不随 $k$ 变），证明 Wronskian 的原点项仍为零。对零势写出与 Dirichlet 自由壁比较时的 $\delta,\tau$；若改用同 Robin 边界的零势作参考，相对延迟又是多少？

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 令 Dirichlet 半线势在 $[0,R_0]$ 为常数 $V_0>0$，外侧为零。对 $0<k<\sqrt{V_0}$，用 $\sinh$ 内解与自由区的对数导数匹配，求低能相位的一次项与 $\tau(k^2)$ 的主项，说明为何主项可以为负。

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 固定同一势，取 $R_2>R_1\ge R_0$。直接计算 $\mathcal D_{R_2}-\mathcal D_{R_1}$，验证 (15.2) 给同一个 $\tau$。若只使用 (15.3) 的最后一个粗下界，哪个观察半径给的界更强？

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
