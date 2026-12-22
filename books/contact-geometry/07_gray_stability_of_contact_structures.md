# 第七章　Gray 稳定性：移动接触平面而非固定接触形式

同一个接触平面场可以由许多不同的接触形式定义，因为乘一个正函数并不会改变它的核。反过来，若接触平面场本身随参数缓慢转动，能否移动流形上的点，把新的平面场重新对准旧的？这不是逐点选一个线性同构就能解决的：这些选择必须来自同一族微分同胚。本章沿着接触平面解一个无穷小方程，得到这一族流。得到的结论是接触结构稳定，不是 Reeb 向量场、周期或接触形式的每个数值都稳定；这些不同层次也可以用具体例子分开。

## 7.1 把拉回方程限制到接触平面

令 $M^{2n+1}$ 为闭流形，即紧且无边界，设 $\alpha_t$ 是 $0\le t\le1$ 上的一族光滑接触形式。写 $\xi_t=\ker\alpha_t$、$R_t=R_{\alpha_t}$。目标是构造从恒等映射出发的同痕 $\phi_t$，使
$$
\phi_t^*\alpha_t=e^{g_t}\alpha_0 .
\tag{7.1}
$$
$\alpha_t$ 和 $\phi_t$ 都随参数变化。若生成场为 $X_t=\partial_t\phi_t\circ\phi_t^{-1}$，则
$$
\partial_t(\phi_t^*\alpha_t)=\phi_t^*(\dot\alpha_t+\mathcal L_{X_t}\alpha_t).
\tag{7.2}
$$
此处的点导数 $\dot\alpha_t$ 固定流形上的点取值，而第二项才是沿点的移动产生的变化。

**定理 7.1（Gray 稳定性）。** 由
$$
X_t\in\xi_t,\qquad
\bigl(\iota_{X_t}d\alpha_t\bigr)|_{\xi_t}
=-\dot\alpha_t|_{\xi_t}
\tag{7.3}
$$
唯一确定一个光滑时变向量场。它从时间 $0$ 出发的流 $\phi_t$ 在全区间有定义，并满足 (7.1)，其中
$$
g_t(p)=\int_0^t\dot\alpha_s(R_s)\bigl(\phi_s(p)\bigr)\,\mathrm ds.
\tag{7.4}
$$
因而 $\phi_t$ 将余定向的 $\xi_0$ 送到 $\xi_t$。

**证明。** 第三章的接触判别给 $d\alpha_t|_{\xi_t}$ 非退化，因此 (7.3) 在每点是可逆的线性系统，且随 $(t,p)$ 光滑，所以给光滑的 $X_t$。由 $\alpha_t(X_t)=0$ 和 Cartan 公式，有 $\mathcal L_{X_t}\alpha_t=\iota_{X_t}d\alpha_t$；因此 $\dot\alpha_t+\mathcal L_{X_t}\alpha_t$ 在 $\xi_t$ 上为零，必为 $k_t\alpha_t$。将 $R_t$ 代入，用 $d\alpha_t(X_t,R_t)=0$，得 $k_t=\dot\alpha_t(R_t)$。由紧致性，光滑时变场在整个有限时间区间上有流；没有从有界时间中逃离所有紧集的问题。将方程代入 (7.2)，对每个固定的出发点得到一阶标量线性方程
$$
\partial_t(\phi_t^*\alpha_t)=(k_t\circ\phi_t)(\phi_t^*\alpha_t).
$$
初值是 $\alpha_0$，积分即给 (7.1) 与 (7.4)。指数因子正，故不只保持核也保持余定向。

若一开始给的是一族光滑余定向接触平面场而不是形式，选固定的背景黎曼度量，取每个 $\xi_t$ 的正向单位法向量对应的一形式，就是一族光滑的全局代表。任何正倍数代表仍是接触形式，因为 $\alpha\wedge(d\alpha)^n$ 在缩放 $\alpha\mapsto f\alpha$ 后乘 $f^{n+1}$。

## 7.2 代表的选择和支撑

**命题 7.2（横向部分只由平面场的路径决定）。** 若 $\widetilde\alpha_t=e^{h_t}\alpha_t$，用 (7.3) 构造的生成场与原来相同。比例因子随代表变化为
$$
\widetilde g_t=g_t+h_t\circ\phi_t-h_0 .
\tag{7.5}
$$

**证明。** 在 $\xi_t$ 上，
$$
d\widetilde\alpha_t|_{\xi_t}=e^{h_t}d\alpha_t|_{\xi_t},\qquad
\dot{\widetilde\alpha}_t|_{\xi_t}=e^{h_t}\dot\alpha_t|_{\xi_t}.
$$
式 (7.3) 的两端被同乘一个正因子，故唯一解不变。再直接把 $\phi_t^*\widetilde\alpha_t=e^{h_t\circ\phi_t}\phi_t^*\alpha_t$ 代回 (7.1)，写成相对于 $\widetilde\alpha_0$ 的比例，得 (7.5)。

如果在一个固定开集 $U$ 上，所有 $\xi_t$ 都等于 $\xi_0$，则在 $U$ 上 $\alpha_t=f_t\alpha_0$，$f_t>0$。因此 $\dot\alpha_t|_{\xi_t}=0$，由 (7.3) 得 $X_t=0$；从 $U$ 出发的点沿同痕不动。特别地，在非紧流形上若整族平面场只在同一个紧集内改变，上述命题仍给紧支撑的时变场，有限时间流全局有定义：它在紧集外为零，在紧集内可由有限张流图或时变常微分方程的延拓判据控制。若一个固定边界附近的平面场不变，流也不会碰触或越过边界。

**例 7.3（三维环面上旋转的一族）。** 在 $T^3=(\mathbb R/2\pi\mathbb Z)^3$ 上取坐标 $(x,y,z)$，设 $\theta(0)=0$，并令
$$
\alpha_t=\cos(z+\theta(t))\,\mathrm dx+\sin(z+\theta(t))\,\mathrm dy,\qquad
\beta_t=-\sin(z+\theta(t))\,\mathrm dx+\cos(z+\theta(t))\,\mathrm dy.
$$
有 $d\alpha_t=\mathrm dz\wedge\beta_t$，$\alpha_t,\mathrm dz,\beta_t$ 处处线性无关，故每个 $\alpha_t$ 都是接触形式。$\dot\alpha_t=\dot\theta(t)\beta_t$，于是 $X_t=-\dot\theta(t)\partial_z$ 正好满足 (7.3)。流为 $(x,y,z)\mapsto(x,y,z-\theta(t))$，它将 $z+\theta(t)$ 拉回 $z$，所以这里甚至有 $\phi_t^*\alpha_t=\alpha_0$。这个严格等式来自该族的特殊变化方向，不是 Gray 稳定性的普遍要求。

## 7.3 什么时候连形式也能保持

**命题 7.4（严格拉回的一阶方程）。** 给定 $\alpha_t$，存在满足 $\phi_0=\operatorname{id}$、$\phi_t^*\alpha_t=\alpha_0$ 的同痕，当且仅当存在光滑的实函数族 $H_t$，满足
$$
R_t(H_t)=-\dot\alpha_t(R_t).
\tag{7.6}
$$
特别地，对每个固定时刻 $t$ 的闭 Reeb 轨道，$\dot\alpha_t(R_t)$ 沿这一闭轨道的时间积分必须为零。

**证明。** 若严格同痕存在，令 $H_t=\alpha_t(X_t)$。严格要求在 (7.2) 中就是
$$
\dot\alpha_t+\iota_{X_t}d\alpha_t+dH_t=0 .
\tag{7.7}
$$
代入 $R_t$，中间项为零，得 (7.6)。反之若找到光滑 $H_t$，写 $X_t=H_tR_t+Y_t$，其中 $Y_t\in\xi_t$，用非退化性唯一解
$$
(\iota_{Y_t}d\alpha_t)|_{\xi_t}
=-(\dot\alpha_t+dH_t)|_{\xi_t}.
$$
(7.7) 在 $\xi_t$ 上由构造成立，在 $R_t$ 上由 (7.6) 成立，因此处处成立。在闭流形上积分这个时变场并使用 (7.2)，严格拉回得证。沿某个固定 $t$ 的闭 Reeb 轨道对 (7.6) 积分，左端是 $H_t$ 的端值之差，为零，故得到必要条件。仅有这些闭轨道的条件时，本章没有断言全局方程一定有解。

另一个必要条件是总接触体积守恒：若 $\phi_t^*\alpha_t=\alpha_0$，则 $\phi_t$ 也把 $\alpha_t\wedge(d\alpha_t)^n$ 拉回 $\alpha_0\wedge(d\alpha_0)^n$，积分相等。例如 $\alpha_t=(1+t)\alpha_0$ 一直定义同一个余定向接触结构，恒等映射就是一种 Gray 同痕；但总接触体积乘了 $(1+t)^{n+1}$，当 $t>0$ 时不可能有严格拉回。即使总接触体积不变，也可能被 (7.6) 的轨道条件挡住，练习 7.5 给出这种现象。

稳定性定理的历史可参阅 [Gray 的原文](https://doi.org/10.2307/1970192)；现代接触形式表述可对照 [Geiges, *Contact geometry*](https://arxiv.org/abs/math/0307242)。这里的方向选择、比例因子和严格条件均在本章直接推导。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 在 $T^3$ 上令 $\alpha_t=\cos z\,\mathrm dx+(\sin z+t\cos z)\,\mathrm dy$。验证它处处接触，求 $R_t$、式 (7.3) 的 $X_t$ 和比例系数 $\dot\alpha_t(R_t)$。在 $\cos z_0\ne0$ 的点上求沿 $\phi_t$ 的 $\tan z_t$ 与比例因子；说明 $\cos z_0=0$ 的点如何移动。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 已知 Gray 同痕满足 $\phi_t^*\alpha_t=e^{g_t}\alpha_0$。求唯一函数族 $h_t$、$h_0=0$，使 $\phi_t^*(e^{h_t}\alpha_t)=\alpha_0$。说明这为何不意味着原来的 $\alpha_t$ 有严格同痕，以及改变代表之后按 (7.3) 解出来的生成场是否会改变。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 假设在开集 $U$ 上 $\alpha_t=e^{b_t}\alpha_0$，其中 $b_0=0$，允许 $b_t$ 随位置变化。证明 $X_t$ 在 $U$ 上为零、$\phi_t$ 在 $U$ 上是恒等映射，并且 $g_t|_U=b_t$。当 $U=M\setminus K$ 且 $K$ 紧时，说明 $\phi_t$ 如何作用于 $K$。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 在三维闭流形上，固定一个背景黎曼体积 $\mathrm dV$，假定接触形式 $\alpha$ 满足 $\alpha\wedge d\alpha\ge c\,\mathrm dV$、$c>0$。设 $\|\alpha\|_\infty\le A$、$\|d\alpha\|_\infty\le B$，扰动一形式 $\eta$ 满足 $\|\eta\|_\infty,\|d\eta\|_\infty\le\varepsilon$。证明在 $\varepsilon(A+B)+\varepsilon^2<c$ 时，整个直线路径 $\alpha_t=\alpha+t\eta$ 都是接触形式。由此说明端点的余定向平面场为何同痕。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 在 $T^3$ 上取 $\alpha_0=\cos z\,\mathrm dx+\sin z\,\mathrm dy$，并令 $\alpha_t=c(t)e^{t\cos y}\alpha_0$，其中 $c(t)>0$ 选成总接触体积始终等于 $t=0$ 的体积。求 $c(0),c'(0)$。用 $z=0,y=0$ 上的一条闭 Reeb 轨道证明：尽管核与总体积都不变，这个形式族仍没有从恒等映射出发的严格同痕。

</div>
