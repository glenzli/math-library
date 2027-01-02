# 第二十六章　把一块区域的能量罚得越来越重，它会不会变成墙

考虑区间上的热扩散，在右半区叠加逐渐增强的吸收项。有限吸收强度下，状态空间仍为整个区间上的函数空间；极限状态空间则可能缩减为左半区上的函数子空间。本章研究单调递增闭二次型的极限及相应预解算子和热半群的收敛，并以 Dirichlet 边界问题为例。

## 26.1　先把所有有限能量的状态收集起来

设 $a_n$ 是 $\mathcal H$ 上稠密定义、闭、非负的对称形式（复空间上取 Hermite 形式），记 $a_n[u]=a_n(u,u)$。假设
$$
 D(a_{n+1})\subset D(a_n),\qquad
 a_n[u]\le a_{n+1}[u]\quad (u\in D(a_{n+1})).
$$
将二次型在各自定义域之外的扩展值规定为 $+\infty$。定义
$$
 D_\infty=\{u:\sup_n a_n[u]<\infty\},\quad
 a_\infty[u]=\sup_n a_n[u]\quad(u\in D_\infty),\quad
 \mathcal H_\infty=\overline{D_\infty}^{\mathcal H}.
$$
$D_\infty$ 是线性空间，因为对每个 $n$，$\sqrt{a_n[\cdot]}$ 是半范数。极化恒等式将 $a_n(u,v)$ 表示为有限个二次型值的线性组合；对 $u,v\in D_\infty$，各二次型值均有有限极限，故 $a_\infty(u,v)=\lim_n a_n(u,v)$ 定义了双线性或半双线性形式，其对角值正是上述极限二次型。

**引理 26.1（极限形式仍闭）。** $a_\infty$ 在 $\mathcal H_\infty$ 上稠密且闭，未必在原 $\mathcal H$ 上稠密定义。

**证明。** 稠密性由 $\mathcal H_\infty$ 的定义成立。令 $(u_j)$ 关于形式范数 $\bigl(\|u\|^2+a_\infty[u]\bigr)^{1/2}$ 是 Cauchy 列；它在 $\mathcal H$ 中有极限 $u$。对每个固定 $k$，由闭性，该序列在第 $k$ 个形式范数下亦收敛至 $u$，且 $u\in D(a_k)$。给定 $\epsilon>0$，若 $j,\ell$ 足够大，则对所有 $k$ 都有 $\|u_j-u_\ell\|^2+a_k[u_j-u_\ell]\le\epsilon^2$。固定 $k$ 和 $j$ 令 $\ell\to\infty$，再对 $k$ 取上确界，得到 $\|u_j-u\|^2+\sup_k a_k[u_j-u]\le\epsilon^2$。该估计首先证明 $u_j-u$、从而 $u$ 属于 $D_\infty$，继而证明原序列依极限形式范数收敛。

## 26.2　最小化静态能量，得到强预解极限

由[第十八章](18_closed_forms_and_friedrichs_extension.md)，令 $A_n$ 为 $a_n$ 对应的非负自伴算子，$A_\infty$ 为 $a_\infty$ 在 $\mathcal H_\infty$ 上的对应算子。记 $P_\infty$ 为原空间到 $\mathcal H_\infty$ 的正交投影。

**定理 26.2（递增闭形式的强预解极限）。** 对任意 $f\in\mathcal H$，
$$
 (I+A_n)^{-1}f\longrightarrow (I+A_\infty)^{-1}P_\infty f
 \qquad\text{在 }\mathcal H\text{ 范数中}.
\tag{26.1}
$$
若 $\mathcal H_\infty=\mathcal H$，相应热半群在每个有界时间区间上强一致收敛；若 $\mathcal H_\infty\ne\mathcal H$，正时刻的极限是 $e^{-tA_\infty}P_\infty$，在不含零的紧时间区间上一致强收敛。

**证明。** 固定 $f$，定义 $J_n(u)=\|u-f\|^2+a_n[u]$，闭形式的预解方程说明其唯一极小点是 $u_n=(I+A_n)^{-1}f$。极限泛函 $J_\infty$ 的极小点是 $u_\infty=(I+A_\infty)^{-1}P_\infty f$；在 $\mathcal H_\infty$ 中，$\|u-f\|^2$ 与 $\|u-P_\infty f\|^2$ 仅相差一个常数。由于 $J_n(u_n)\le J_n(0)=\|f\|^2$，$u_n$ 在 $\mathcal H$ 有界，可取弱收敛子列 $u_{n_j}\rightharpoonup u$。

对固定 $k$，$J_k$（在域外取无穷）在弱收敛意义下下半连续：若相应能量值的下极限有限，选取能量值趋于该下极限的子列，其第 $k$ 形式范数有界；再取在形式 Hilbert 空间中弱收敛的子列，由连续嵌入可知其在原空间的弱极限仍为 $u$。范数项和形式半范数项都是该 Hilbert 空间中弱下半连续的。故 $J_k(u)\le\liminf_j J_{n_j}(u_{n_j})$，这里使用了 $n_j\ge k$ 后的单调性。对 $k$ 取上确界，再用 $J_n(u_n)\le J_n(u_\infty)\le J_\infty(u_\infty)$，得到
$$
 J_\infty(u_\infty)\le J_\infty(u)
 \le \liminf_j J_{n_j}(u_{n_j})\le J_\infty(u_\infty).
$$
因此极小值沿子列收敛至 $J_\infty(u_\infty)$；由于各 $J_n$ 逐点递增，其全列极小值也递增至同一极限。展开平方并利用 $u_n$ 的一阶变分条件，
$$
 J_n(u_\infty)-J_n(u_n)=\|u_\infty-u_n\|^2+a_n[u_\infty-u_n]\longrightarrow0.
\tag{26.2}
$$
这给出 (26.1) 的强收敛。若极限域稠密，直接用[上一章](25_strong_resolvent_and_heat_semigroup_convergence.md)。若不稠密，极限预解算子在 $\mathcal H_\infty^\perp$ 上为零；上一章的连续函数 $F_t$ 在零点取零值，所以正时刻得到 $e^{-tA_\infty}P_\infty$。利用相同的有限时间网格论证可得不含零时刻的紧区间上一致强收敛；但在补空间中的非零初值被正时刻极限映为零，所以该极限不能延拓为原空间上满足零时刻为恒等算子的强连续半群。

## 26.3　两个情形：未必缩空间，也未必保留整个空间

**例 26.3（有限谱权截断）。** 在 $\ell^2$ 上，$a_n[u]=\sum_{k\ge1}\min(k,n)|u_k|^2$。极限域是 $\sum_k k|u_k|^2<\infty$ 的序列，包含有限支撑向量，故极限空间仍是整个 $\ell^2$。极限算子是无界乘法 $u_k\mapsto k u_k$，该算子并非 $A_n$ 的有界算子范数极限，但其热半群对任意 $\ell^2$ 初值在零时刻强连续。

**例 26.4（Dirichlet 硬壁极限）。** 在 $L^2(0,1)$ 上，取固定域 $H_0^1(0,1)$，
$$
 a_n[u]=\int_0^1 |u'|^2\,dx+n\int_{1/2}^1|u|^2\,dx .
$$
对固定 $n$，第二项是关于 $L^2$ 范数有界的非负二次型扰动，因此形式范数与原来的 $H^1$ 范数等价，形式闭。极限形式的域由右半区几乎处处为零的 $H_0^1(0,1)$ 函数组成。由一维 Sobolev 函数的连续代表和零延拓，这些函数恰对应 $H_0^1(0,1/2)$；极限空间是在右半区置零的 $L^2(0,1/2)$。所以静态解与正时刻的热半群作用均收敛至左半区的 Dirichlet 解的零延拓，界面 $1/2$ 形成新的齐次 Dirichlet 边界。极限轨道以原初值为零时刻值而保持强连续，当且仅当该初值几乎处处支撑在极限子空间对应的区域内。

## 习题

<div data-mb-exercise="ch26-ex01">

**习题 26.1。** 在定理 26.2 的设定下，证明 $a_n[u_n]\to a_\infty[u_\infty]$ 及 $a_n[u_n-u_\infty]\to0$，并说明 $a_\infty[u_n]$ 按扩展值约定可能为 $+\infty$；此时 $u_n$ 不属于极限二次型的定义域。

</div>

<div data-mb-exercise="ch26-ex02">

**习题 26.2。** 在例 26.3 中直接计算预解算子之差的算子范数，以及对固定 $t>0$ 的热算子之差的算子范数。证明对任意 $T>0$，该热半群在 $t\in[0,T]$ 上不依算子范数一致收敛。

</div>

<div data-mb-exercise="ch26-ex03">

**习题 26.3。** 在二维实空间取 $A_n=\begin{pmatrix}2&1\\1&2+n\end{pmatrix}$，求 $(I+A_n)^{-1}$ 的极限并给出误差阶。由 (26.1) 重新导出该极限，并说明为何它不属于整个二维空间上有限矩阵的预解算子。

</div>

<div data-mb-exercise="ch26-ex04">

**习题 26.4。** 在例 26.4 中，若 $f$ 支持在右半区，令 $u_n=(I+A_n)^{-1}f$。由变分方程证明 $\|u_n\|_{L^2(1/2,1)}\le\|f\|_{L^2}/n$ 和 $\|u_n\|_{L^2(0,1)}\le\|f\|_{L^2}/\sqrt n$。

</div>

<div data-mb-exercise="ch26-ex05">

**习题 26.5。** 在 $\ell^2$ 中令 $a_n[u]=\sum_{k=1}^n|u_k|^2$。给出 $a_\infty$ 与强预解极限，但证明对应预解算子不在算子范数下收敛。对每个固定正时刻，求热算子之差的算子范数。

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)
