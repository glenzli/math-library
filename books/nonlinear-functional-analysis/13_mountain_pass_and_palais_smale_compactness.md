# 第十三章　最低的一条过山路线，为什么会给出另一个驻点

如果两个低能状态之间隔着一道高地，把能量降得再低也不会发现这道高地上的驻点。可以换一个问题：对每一条连接路线，先取它的最高能量；在所有路线之间，再把这个最高值压到尽量低。这个次序不能倒过来。本章将 Ekeland 原理用在「路线的最高值」上，证明路线接近最优时，最高点中至少有一个点已经接近驻点；能否找到真正驻点，还要看这些点是否有强收敛子列。

## 13.1 路线之间取最小，路线里面取最大

设 $H$ 为实 Hilbert 空间，$F:H\to\mathbb R$ 为 $C^1$ 函数，选两个固定端点 $a,b$。记
$$
\Gamma=\{\gamma\in C([0,1],H):\gamma(0)=a,\ \gamma(1)=b\},\qquad
\Phi(\gamma)=\max_{t\in[0,1]}F(\gamma(t)),\qquad
c=\inf_{\gamma\in\Gamma}\Phi(\gamma).
$$
$\Gamma$ 以一致距离为完备度量空间，因为连续函数的一致极限仍连续，且保持端点。直线路线说明 $c$ 有有限上界，而端点值给它下界。本章假设 $c>\max(F(a),F(b))$。一个容易验证的充分条件是：某个以 $a$ 为中心的球半径为 $r<\|b-a\|$，而整个球面上 $F\ge h>\max(F(a),F(b))$。对每条路线，距离 $a$ 从零连续地变到大于 $r$，一定经过球面，所以 $c\ge h$。

$\Phi$ 在一致距离下连续。确实，若 $\gamma_j\to\gamma$ 一致，但 $F(\gamma_j(t))-F(\gamma(t))$ 没有一致趋零，就可取一列反例时刻，在 $[0,1]$ 中收敛到同一个时刻。两列状态都趋向 $\gamma$ 在该时刻的值，由 $F$ 连续性产生矛盾。因此两列曲线上的函数值一致接近，它们的最大值也接近。这一步不需要 $F$ 在全体有界集上一致连续。

## 13.2 要压低最大值，就须压低所有可能的最高点

对固定 $\gamma$，令 $K=\{t:F(\gamma(t))=\Phi(\gamma)\}$。这是非空紧集。若 $v:[0,1]\to H$ 连续、且 $v(0)=v(1)=0$，则 $\gamma+s v$ 仍在路径空间内。它满足
$$
\limsup_{s\downarrow0}\frac{\Phi(\gamma+s v)-\Phi(\gamma)}s
\le \max_{t\in K}\langle\nabla F(\gamma(t)),v(t)\rangle .
\tag{13.1}
$$

**证明。** 有一致的一阶展开
$$
F(\gamma(t)+s v(t))=F(\gamma(t))
+s\langle\nabla F(\gamma(t)),v(t)\rangle+o(s).
$$
这是因为所有状态 $\gamma(t)+r v(t)$（$t\in[0,1],0\le r\le s_0$）构成紧集，梯度在其上一致连续，沿该小线段积分即可得统一余项。故差商有界。取一列 $s\downarrow0$ 逼近左边的上极限，并在相应最高点中选取时刻 $t_s$；再取子列使 $t_s\to t_*$。一致展开说明 $F(\gamma(t_s))\to\Phi(\gamma)$，故 $t_*\in K$。在差商中舍去非正的 $F(\gamma(t_s))-\Phi(\gamma)$，其余部分取极限即为在 $t_*$ 的方向导数，不超过右边最大值。

式（13.1）尤其说明：若路径最高点不止一个，只压低其中一个不足以控制整个最大值；需要同时给这些点安排下降方向。

## 13.3 从可近似的山路高度到真正的驻点

称 $F$ 在水平 $c$ 满足 Palais–Smale 条件，若任何满足 $F(x_j)\to c$、$\|\nabla F(x_j)\|\to0$ 的序列都含强收敛子列。这是只针对所讨论水平的紧性条件。

**定理 13.2（山路临界点）。** 若 $c>\max(F(a),F(b))$，就能找到序列 $x_j$ 使 $F(x_j)\to c$、$\|\nabla F(x_j)\|\to0$。若 $F$ 在 $c$ 满足 Palais–Smale 条件，则存在 $x_*$ 使 $F(x_*)=c$ 且 $\nabla F(x_*)=0$。

**证明。** 给 $\eta>0$，取 $\Phi(\gamma_0)\le c+\eta^2$，对 $\Gamma$ 上的 $\Phi$ 应用定理 12.1，取精度 $\eta^2$、距离参数 $\eta$。得到一条 $\gamma$ 使
$$
c\le\Phi(\gamma)\le c+\eta^2,\qquad
\Phi(\widetilde\gamma)\ge \Phi(\gamma)-\eta\|\widetilde\gamma-\gamma\|_\infty
\quad(\widetilde\gamma\in\Gamma).
$$
令 $K$ 为 $\gamma$ 的最高时刻集；由端点能量严格低于 $c$，它与 $0,1$ 不相交。若 $\|\nabla F(\gamma(t))\|>\eta$ 对所有 $t\in K$ 成立，由紧性最小值 $m$ 也大于 $\eta$。选连续函数 $0\le\zeta\le1$，在 $K$ 上等于一，在端点为零（例如在包含 $K$ 的内部闭区间上取一，再线性降到两个端点的零）。置
$$
v(t)=-\zeta(t)\frac{\nabla F(\gamma(t))}{\max\{m,\|\nabla F(\gamma(t))\|\}} .
$$
这给合法扰动，且 $\|v\|_\infty\le1$。在 $K$ 上方向导数不超过 $-m$。故（13.1）给该扰动下最大值的上右斜率至多 $-m$；Ekeland 不等式却给下界 $-\eta$，矛盾。因此有最高时刻 $t$ 的梯度范数不超过 $\eta$。取 $x_j=\gamma(t)$，让 $\eta=1/j$，即得所需的近似驻点序列。若有 Palais–Smale 条件，取强收敛子列，再由 $F,\nabla F$ 连续得到真正的临界点。一般临界点理论的经典原文见 [Ambrosetti 与 Rabinowitz](https://doi.org/10.1016/0022-1236(73)90051-7)。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**13.1** 对实直线上的 $F(x)=(x^2-1)^2$，端点 $a=-1,b=1$。求山路高度、核对在此水平的 Palais–Smale 条件，并找出所得驻点。它是否为局部极小？

</div>

<div data-mb-exercise="ch13-ex02">

**13.2** 在实 Hilbert 空间取一个单位向量 $e$，写 $x=s e+w$、$w\perp e$。设 $F(x)=(s^2-1)^2+\|w\|^2$，端点为 $\pm e$。求山路高度并证明 Palais–Smale 条件成立，即使闭有界球不紧。

</div>

<div data-mb-exercise="ch13-ex03">

**13.3** 取 $F(x,y)=(x^2-1)^2+e^{-y}$，端点为 $(-1,1),(1,1)$。用上升、横跨和下降的折线路径算出山路高度，再说明为何没有临界点。写出一个使 Palais–Smale 条件失败的具体序列。

</div>

<div data-mb-exercise="ch13-ex04">

**13.4** 在 $\mathbb R^2$ 上取 $F(x,y)=x+y$，$\gamma(t)=(2\sin^2(2\pi t),0)$、$v(t)=(0,\sin(2\pi t))$。算出（13.1）右边和 $\Phi(\gamma+s v)$（$s>0$）。同一扰动为何降低了一个旧最高点，却提高了整条路径的最高值？

</div>

<div data-mb-exercise="ch13-ex05">

**13.5** 在无限维实 Hilbert 空间，取 $F(x)=(\|x\|^2-1)^2$。证明它在水平零不满足 Palais–Smale 条件，但在水平一满足，说明这个条件为什么要注明水平。

</div>
