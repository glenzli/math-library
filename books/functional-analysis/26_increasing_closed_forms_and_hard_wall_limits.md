# 第二十六章　把一块区域的能量罚得越来越重，它会不会变成墙

在一个区间上让热扩散，同时在右半区加上一道越来越强的吸收，直觉会说最后等于把右半区拿掉。但有限吸收时，状态仍定义在整个区间；极限时，右半区的数据甚至可能在任意正时刻都不再出现。要弄明白极限在哪个空间上演化，可以先从能量形式入手，再用上一章的静态读数判断热半群。

## 26.1　先把所有有限能量的状态收集起来

设 $a_n$ 是 $\mathcal H$ 上稠密定义、闭、非负的对称形式（复空间上取 Hermite 形式），记 $a_n[u]=a_n(u,u)$。假设
$$
 D(a_{n+1})\subset D(a_n),\qquad
 a_n[u]\le a_{n+1}[u]\quad (u\in D(a_{n+1})).
$$
把形式的平方读数在各自定义域外记为 $+\infty$。定义
$$
 D_\infty=\{u:\sup_n a_n[u]<\infty\},\quad
 a_\infty[u]=\sup_n a_n[u]\quad(u\in D_\infty),\quad
 \mathcal H_\infty=\overline{D_\infty}^{\mathcal H}.
$$
$D_\infty$ 是线性空间，因为对每个 $n$，$\sqrt{a_n[\cdot]}$ 是半范数。极化恒等式把 $a_n(u,v)$ 写成有限个对角量的组合；对 $u,v\in D_\infty$，组合中的每个对角量都有有限极限，故 $a_\infty(u,v)=\lim_n a_n(u,v)$ 定义了双线性或半双线性形式，和上述平方读数相符。

**引理 26.1（极限形式仍闭）。** $a_\infty$ 在 $\mathcal H_\infty$ 上稠密且闭，未必在原 $\mathcal H$ 上稠密定义。

**证明。** 稠密性由 $\mathcal H_\infty$ 的定义成立。令 $(u_j)$ 关于形式范数 $\bigl(\|u\|^2+a_\infty[u]\bigr)^{1/2}$ 是 Cauchy 列；它在 $\mathcal H$ 中有极限 $u$。对每个固定 $k$，闭性保证同一列在第 $k$ 个形式范数下也趋于 $u$，且 $u\in D(a_k)$。给定 $\epsilon>0$，若 $j,\ell$ 足够大，则对所有 $k$ 都有 $\|u_j-u_\ell\|^2+a_k[u_j-u_\ell]\le\epsilon^2$。固定 $k$ 和 $j$ 令 $\ell\to\infty$，再对 $k$ 取上确界，得到 $\|u_j-u\|^2+\sup_k a_k[u_j-u]\le\epsilon^2$。这先证明 $u_j-u$、从而 $u$ 属于 $D_\infty$，再证明形式范数内的收敛。

## 26.2　最小化静态能量，得到强预解极限

由[第十八章](18_closed_forms_and_friedrichs_extension.md)，令 $A_n$ 为 $a_n$ 对应的非负自伴算子，$A_\infty$ 为 $a_\infty$ 在 $\mathcal H_\infty$ 上的对应算子。记 $P_\infty$ 为原空间到 $\mathcal H_\infty$ 的正交投影。

**定理 26.2（递增闭形式的强预解极限）。** 对任意 $f\in\mathcal H$，
$$
 (I+A_n)^{-1}f\longrightarrow (I+A_\infty)^{-1}P_\infty f
 \qquad\text{在 }\mathcal H\text{ 范数中}.
\tag{26.1}
$$
若 $\mathcal H_\infty=\mathcal H$，相应热半群在每个有界时窗上强一致收敛；若 $\mathcal H_\infty\ne\mathcal H$，正时刻的极限是 $e^{-tA_\infty}P_\infty$，在远离零时刻的紧区间上一致强收敛。

**证明。** 对固定 $f$ 写 $J_n(u)=\|u-f\|^2+a_n[u]$，闭形式的预解方程说明其唯一极小者是 $u_n=(I+A_n)^{-1}f$。极限泛函 $J_\infty$ 的极小者是 $u_\infty=(I+A_\infty)^{-1}P_\infty f$；在 $\mathcal H_\infty$ 中，$\|u-f\|^2$ 与 $\|u-P_\infty f\|^2$ 只差常数。由于 $J_n(u_n)\le J_n(0)=\|f\|^2$，$u_n$ 在 $\mathcal H$ 有界，可取弱收敛子列 $u_{n_j}\rightharpoonup u$。

对固定 $k$，$J_k$（在域外取无穷）关于弱收敛下半连续：若相关下极限有限，取达到该下极限的子列，其第 $k$ 形式范数有界；再取在形式 Hilbert 空间中弱收敛的子列，连续嵌入使其弱极限仍是 $u$。范数项和形式半范数项都是该 Hilbert 空间中弱下半连续的。故 $J_k(u)\le\liminf_j J_{n_j}(u_{n_j})$，这里使用了 $n_j\ge k$ 后的单调性。对 $k$ 取上确界，再用 $J_n(u_n)\le J_n(u_\infty)\le J_\infty(u_\infty)$，得到
$$
 J_\infty(u_\infty)\le J_\infty(u)
 \le \liminf_j J_{n_j}(u_{n_j})\le J_\infty(u_\infty).
$$
因此极小值沿子列趋向 $J_\infty(u_\infty)$；由于各 $J_n$ 逐点递增，其全列极小值也递增到同一点。最后展开平方并用 $u_n$ 的一阶变分条件，
$$
 J_n(u_\infty)-J_n(u_n)=\|u_\infty-u_n\|^2+a_n[u_\infty-u_n]\longrightarrow0.
\tag{26.2}
$$
这给出 (26.1) 的强收敛。若极限域稠密，直接用[上一章](25_strong_resolvent_and_heat_semigroup_convergence.md)。若不稠密，极限预解算子在 $\mathcal H_\infty^\perp$ 上为零；同章的连续函数 $F_t$ 在零取零，所以正时刻得到 $e^{-tA_\infty}P_\infty$。同样的时间网格给离开零时刻的一致性；但在补空间中的非零初值被正时刻极限完全消去，所以不能把该极限接成原空间上始于恒等的强连续半群。

## 26.3　两个情形：未必缩空间，也未必保留整个空间

**例 26.3（有限谱权截断）。** 在 $\ell^2$ 上，$a_n[u]=\sum_{k\ge1}\min(k,n)|u_k|^2$。极限域是 $\sum_k k|u_k|^2<\infty$ 的序列，包含有限支撑向量，故极限空间仍是整个 $\ell^2$。极限算子是无界乘法 $u_k\mapsto k u_k$，不能把它理解为 $A_n$ 在有界算子范数下的极限，其热演化却仍从任意 $\ell^2$ 初态强连续地开始。

**例 26.4（区间里形成硬墙）。** 在 $L^2(0,1)$ 上，取固定域 $H_0^1(0,1)$，
$$
 a_n[u]=\int_0^1 |u'|^2\,dx+n\int_{1/2}^1|u|^2\,dx .
$$
对固定 $n$，第二项是对 $L^2$ 范数有界的非负惩罚，因此形式范数与原来的 $H^1$ 范数等价，形式闭。极限形式的域由右半区几乎处处为零的 $H_0^1(0,1)$ 函数组成。由一维 Sobolev 函数的连续代表和零延拓，这些函数恰对应 $H_0^1(0,1/2)$；极限空间是在右半区置零的 $L^2(0,1/2)$。所以静态解与正时刻热演化都趋向左半区的 Dirichlet 解并零延拓，界面 $1/2$ 成了新的零边界。起始时刻是否在原整个空间上连续，取决于初值是否已经支持在保留下来的区域。

## 习题

<div data-mb-exercise="ch26-ex01">

**习题 26.1。** 在定理 26.2 的设定下，证明 $a_n[u_n]\to a_\infty[u_\infty]$ 及 $a_n[u_n-u_\infty]\to0$，并区分它们和不一定有定义的 $a_\infty[u_n]$。

</div>

<div data-mb-exercise="ch26-ex02">

**习题 26.2。** 在例 26.3 中直接计算预解算子之差的算子范数，及对固定 $t>0$ 的热算子之差的算子范数。说明这项热收敛对 $t\in[0,T]$ 不是算子范数一致收敛。

</div>

<div data-mb-exercise="ch26-ex03">

**习题 26.3。** 在二维实空间取 $A_n=\begin{pmatrix}2&1\\1&2+n\end{pmatrix}$，求 $(I+A_n)^{-1}$ 的极限并给出误差阶。用 (26.1) 解释相同结果，而不要把极限解释成整个二维平面上一只有限矩阵的预解算子。

</div>

<div data-mb-exercise="ch26-ex04">

**习题 26.4。** 在例 26.4 中，若 $f$ 支持在右半区，令 $u_n=(I+A_n)^{-1}f$。由变分方程证明 $\|u_n\|_{L^2(1/2,1)}\le\|f\|_{L^2}/n$ 和 $\|u_n\|_{L^2(0,1)}\le\|f\|_{L^2}/\sqrt n$。

</div>

<div data-mb-exercise="ch26-ex05">

**习题 26.5。** 在 $\ell^2$ 中让 $a_n[u]=\sum_{k=1}^n|u_k|^2$。给出 $a_\infty$ 与强预解极限，但证明对应预解算子不在算子范数下收敛。对每个固定正时刻，热算子之差的算子范数怎样？

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)
