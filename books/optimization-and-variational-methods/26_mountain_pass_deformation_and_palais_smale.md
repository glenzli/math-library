# 第二十六章　走向另一侧必经的最低山口，为什么会出现驻点

两个低处之间，可能每条路都必须跨过一道高坡。沿所有路径把最高点尽量压低，得到的不是全局最小值，而是越过障碍的最低高度。为什么这个高度会对应一个几乎不动的点？如果附近的梯度都足够大，就能把所有快到山口的路径一起往下推，使一条原本近乎最优的路变得更低，这与定义矛盾。剩下的是另一个独立问题：找到的一串小梯度点，是否真的能在空间里落下来？

## 26.1 先定义哪个路径高度不能压低

设 $X$ 是实 Hilbert 空间，$\Phi:X\to\mathbb R$ 连续可微，且 $\nabla\Phi$ 局部 Lipschitz。固定端点 $u_0,u_1$，令
$$
 \Gamma=\{\gamma\in C([0,1],X):\gamma(0)=u_0,\ \gamma(1)=u_1\},\qquad
               c=\inf_{\gamma\in\Gamma}\max_{s\in[0,1]}\Phi(\gamma(s)).
 \tag{26.1}
$$
至少有线段路径，故 $c<\infty$，且 $c\ge\max(\Phi(u_0),\Phi(u_1))$。若每条路径都经过某个集合 $\Sigma$，且 $\Phi|_\Sigma\ge\alpha>\max(\Phi(u_0),\Phi(u_1))$，那么逼迫路径越过的高度满足 $c\ge\alpha$。常用的 $\Sigma$ 是以 $u_0$ 为中心的一只球的边界，$u_1$ 在球外；证明也适用于其他分隔集合。

## 26.2 如果附近都能下坡，可以压低每一条近最优路径

**引理 26.1（在梯度有下界的能量带上做形变）。** 设 $\varepsilon,\delta>0$，且
$$
        \|\nabla\Phi(x)\|\ge\delta\quad
                 \text{当 } |\Phi(x)-c|\le2\varepsilon .
 \tag{26.2}
$$
存在连续映射 $D:X\to X$：它固定所有能量不在 $(c-2\varepsilon,c+2\varepsilon)$ 内的点，而且
$$
    \Phi(x)\le c+\varepsilon/2\ \Longrightarrow\
                     \Phi(Dx)\le c-\varepsilon,\qquad
             \|Dx-x\|\le2\varepsilon/\delta .
 \tag{26.3}
$$

**证明。** 取一维 Lipschitz 截断 $\chi$，在 $[c-\varepsilon,c+\varepsilon]$ 上等于一，在 $(c-2\varepsilon,c+2\varepsilon)$ 之外等于零，且 $0\le\chi\le1$。令
$$
 V(x)=-\chi(\Phi(x))
       \frac{\nabla\Phi(x)}{\max(\|\nabla\Phi(x)\|^2,\delta^2)} .
$$
这是局部 Lipschitz 向量场，速度处处不超过 $1/\delta$。常微分方程 $x'=V(x)$ 有唯一局部解，并能继续到所有有限正时间：若有限时间内不能延拓，有界速度先给出一个 Cauchy 极限，完备性和该点的局部存在又能继续。解连续依赖初值，令 $D$ 为经过 $2\varepsilon$ 时间后的映射，则位移有 (26.3) 的界。沿轨道
$(\Phi(x(t)))'=-\chi(\Phi(x(t)))$，因为截断非零处已由 (26.2) 保证分母是梯度范数平方。于是能量不增；若起初在 $c-\varepsilon$ 与 $c+\varepsilon/2$ 之间，则向下穿过这段时速率恰为一，不超过 $3\varepsilon/2$ 就降到下端。截断为零处的初值则是固定点。$\square$

**定理 26.2（最低山口必有近临界序列）。** 若 (26.1) 的 $c>\max(\Phi(u_0),\Phi(u_1))$，就存在
$$
                  \Phi(x_j)\longrightarrow c,\qquad
                  \|\nabla\Phi(x_j)\|\longrightarrow0 .
 \tag{26.4}
$$

**证明。** 任取足够小的 $\varepsilon>0$，让两个端点的能量均低于 $c-2\varepsilon$。若 (26.2) 对某个 $\delta>0$ 成立，取一条路径 $\gamma$ 使最大能量不超过 $c+\varepsilon/2$。形变固定两端，因此 $D\circ\gamma\in\Gamma$，但其最大能量至多 $c-\varepsilon$，违反 (26.1)。故在每一个这样的能量带内，梯度范数都不能有正的统一下界。取 $\varepsilon_j\downarrow0$，各选梯度范数小于 $1/j$ 的点，便得 (26.4)。$\square$

原始山路定理可参看 [Ambrosetti 与 Rabinowitz 的论文](https://doi.org/10.1016/0022-1236(73)90051-7)。这里用了较强的梯度局部 Lipschitz 假设，以直接用这个显式向量场完成形变。

## 26.3 哪一步需要 Palais–Smale 紧性

**定义 26.3（给定高度的 Palais–Smale 条件）。** 若每一列满足 (26.4) 的点都具有范数收敛的子列，就称 $\Phi$ 在高度 $c$ 满足 $(\mathrm{PS})_c$。

**推论 26.4（山路临界值）。** 在定理 26.2 的假设下，若另有 $(\mathrm{PS})_c$，则存在 $x_*$ 满足 $\Phi(x_*)=c,\ \nabla\Phi(x_*)=0$。

**证明。** 从 (26.4) 取强收敛子列，分别使用 $\Phi$ 与 $\nabla\Phi$ 的连续性。$\square$

**命题 26.5（紧梯度扰动如何给紧性）。** 若 $\Phi(x)=\|x\|^2/2-G(x)$，每个有限高度的下水平集有界，且 $\nabla G$ 将每个有界序列送成有范数收敛子列的序列，则 $(\mathrm{PS})_c$ 在每个有限高度都成立。

**证明。** 满足 (26.4) 的序列最终落在同一个有界下水平集。将 $\nabla\Phi=x-\nabla G$ 改写成 $x_j=\nabla G(x_j)+\nabla\Phi(x_j)$，在一个使第一项强收敛的子列上，第二项强趋零，故整个子列强收敛。有限维中，若下水平集有界，Bolzano–Weierstrass 也直接给这种紧性。$\square$

**例 26.6（高度确实存在，却找不到山口点）。** 在 $\mathbb R^2$ 取
$$
                   \Phi(x,y)=(x^2-1)^2+e^{-y},
\quad u_0=(-1,\log4),\quad u_1=(1,\log4).
$$
每条路径都跨过 $x=0$，所以其最大值至少是一。先沿 $x=-1$ 上升到高度坐标 $Y$，再横跨到 $x=1$，最后下降到 $u_1$，路径最大值是 $1+e^{-Y}$；让 $Y\to\infty$，得 $c=1$。但 $\partial_y\Phi=-e^{-y}$ 从不为零，根本没有临界点。序列 $(0,j)$ 的能量趋一、梯度趋零，却逃向无穷；它精确指出少的是紧性，而不是分隔条件。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1** 在 $\mathbb R$ 上取 $\Phi(s)=s^2/2-s^4/4$，端点为 $0,2$。用中间值定理求路径高度 $c$，并找一个能量恰为 $c$ 的临界点。为什么 $\Phi$ 整体无下界并不影响这个计算？

</div>

<div data-mb-exercise="ch26-ex02">

**26.2** 在引理 26.1 的同一向量场下，初值能量在 $[c-\varepsilon,c+\varepsilon]$ 时，证明到达 $c-\varepsilon$ 的时间不超过 $2\varepsilon$。说明为什么不宜在梯度很小的地方直接令速度为 $-\nabla\Phi/\|\nabla\Phi\|^2$。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3** 改取 $\Phi(x,y)=(x^2-1)^2+y^2/2$，端点为 $(-1,0),(1,0)$。求山路高度，检查相应临界点的 Hessian，并核对该高度的 Palais–Smale 条件。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4** 在例 26.6 的函数中加入 $\rho y^2/2$，其中 $\rho>0$，并将端点取为 $(-1,y_\rho),(1,y_\rho)$；$y_\rho$ 是 $e^{-y}+\rho y^2/2$ 的唯一最小点。求新的山路高度及临界点。分析 $\rho\downarrow0$ 时高度和临界点各有什么极限行为。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5** 在无限维 Hilbert 空间 $\ell^2$ 取 $\Phi(x)=(\|x\|^2-1)^2$。用标准单位向量列说明，能量和梯度恰好固定也不保证强收敛；再计算其弱极限的能量。

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)
