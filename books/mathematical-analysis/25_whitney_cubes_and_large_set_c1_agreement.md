# 第二十五章　多维 Whitney 一阶延拓与大测度紧集

Lipschitz 函数几乎处处可微，但经典导数未必连续。光滑逼近通常会改变原函数的取值，本章研究另一种近似方式：选择一个测度充分大的紧集，在该集合上同时保持函数值和一阶导数，并在补集上构造延拓。多维情形中，采用按到原紧集距离确定尺度的立方体分解，取代一维补区间上的插值方法。

## 25.1　一阶 Whitney 数据的相容性

设 $n\ge1$，$E\subset\mathbb R^n$ 为非空紧集，给定连续的函数值数据 $a:E\to\mathbb R$、梯度数据 $g:E\to\mathbb R^n$。对 $p\in E$，令仿射函数 $L_p(x)=a(p)+g(p)\cdot(x-p)$。假定
$$
 \omega(r)=
 \sup_{\substack{p,q\in E\\0<|p-q|\le r}}
 \left(|g(p)-g(q)|+
       \frac{|a(p)-L_q(p)|}{|p-q|}\right)\longrightarrow0
 \quad(r\downarrow0),
 \tag{25.1}
$$
空上确界取零；由于 $\omega(r)\to0$ 当 $r\downarrow0$，且 $a,g$ 在紧集上有界，所以 $\omega(r)$ 在任意有限正尺度均为有限值。第一项控制梯度数据的一致连续性，第二项控制两点函数值间的线性近似余项。若存在一个 $C^1$ 函数，其函数值和梯度在 $E$ 上等于给定数据，(25.1) 必成立：对所有充分接近的点对沿连接线段应用微积分基本定理，再用梯度在 $E$ 的紧邻域的一致连续性。以下证明对一阶数据，这个要求也是充分的；它推广了[一维紧集的一阶延拓](23_whitney_c1_extension_on_closed_sets_of_the_line.md)。

**定理 25.1（紧集上的 Whitney 一阶延拓）。** 在 (25.1) 下，存在 $F\in C^1(\mathbb R^n)$ 满足 $F|_E=a$、$\nabla F|_E=g$。此外 $F$ 可以取为在 $\mathbb R^n\setminus E$ 上光滑。

**证明。** 先对紧集的补集作立方体分解，再利用单位分解对各立方体附近的仿射函数进行加权组合。

## 25.2　Whitney 立方体分解与单位分解

取固定二进制网格中的半开立方体 $Q$，以 $\operatorname{dist}(Q,E)=\inf\{|z-p|:z\in\overline Q,\ p\in E\}$ 表示闭包到 $E$ 的距离，$\ell(Q)$ 为边长，$d(x,E)=\inf_{p\in E}|x-p|$。二进制网格在每个尺度由半开立方体构成分割，各尺度之间具有唯一的父立方体关系。保留满足
$$
 4\sqrt n\,\ell(Q)\le \operatorname{dist}(Q,E)
 \tag{25.2}
$$
且其二进制父立方体不满足此式的所有 $Q$。对任意 $x\notin E$，包含 $x$ 的充分小的立方体满足条件，而充分大的立方体不满足条件（因为距离至多为 $d(x,E)$），具体地，小立方体的闭包到 $E$ 的距离至少为 $d(x,E)-\sqrt n\,\ell(Q)$，故边长充分小时满足条件。若一个立方体满足条件，则它的任一子立方体亦满足条件（距离不减、边长减小）。因此沿包含 $x$ 的祖先链向上，存在唯一极大合格立方体；由半开网格的嵌套或互不相交性质，不同极大立方体互不相交。所有这样的立方体恰好覆盖 $\mathbb R^n\setminus E$。因父立方体不满足 (25.2)，且其直径为 $2\sqrt n\,\ell(Q)$，有
$$
 4\sqrt n\,\ell(Q)\le\operatorname{dist}(Q,E)
                  \le10\sqrt n\,\ell(Q).
 \tag{25.3}
$$
右侧估计由父立方体到 $E$ 的距离及父立方体的直径之和得到。

把每个 $Q$ 的闭包关于中心放大 $9/8$ 倍，记所得闭立方体为 $Q^+$。任一点 $x\in Q^+$ 到 $\overline Q$ 的距离不超过 $\sqrt n\,\ell(Q)/16$，且到 $\overline Q$ 内任一点的距离不超过 $17\sqrt n\,\ell(Q)/16$。由 (25.3)，
$$
\frac{63}{16}\sqrt n\,\ell(Q)\le d(x,E)\le\frac{177}{16}\sqrt n\,\ell(Q).
$$
这里上界可取 $\overline Q$ 上实现 $\operatorname{dist}(Q,E)$ 的点，再用三角不等式。特别地 $Q^+\subset\mathbb R^n\setminus E$，且 $d(x,E)\asymp_n\ell(Q)$。由尺度可比性，同一点只可能属于有限多个 $Q^+$，而且数量一致有界：所有对应的原立方体都在以该点为中心、半径 $O_n(d(x,E))$ 的球内，边长不小于 $c_n d(x,E)$，原立方体内部又两两不交，用体积比较即可。对外部任一点取足够小的固定邻域，同样的距离上下界和体积比较给出局部有限性。

取光滑函数 $0\le\eta_Q\le1$，在 $Q$ 的闭包上为 $1$，支撑包含于 $Q^+$ 的内部，且 $|\nabla\eta_Q|\le C_n/\ell(Q)$；例如，利用第二十二章的平坦函数制得一元光滑截断，在 $[-1/2,1/2]$ 上为 $1$，支撑包含于 $(-9/16,9/16)$；取 $n$ 个坐标的乘积再作平移和缩放，便得到所需函数及梯度估计。在补集上，分母 $\sum_P\eta_P$ 至少为一，故
$$
 \phi_Q=\frac{\eta_Q}{\sum_P\eta_P},\qquad
 \sum_Q\phi_Q=1,\qquad
 |\nabla\phi_Q|\le C_n/\ell(Q)\quad\text{于 }Q^+.
 \tag{25.4}
$$
导数估计来自商法则：相交的扩大立方体尺度可比，且每点的覆盖重数一致有界。由此得到与各立方体尺度相适应的光滑单位分解。

## 25.3　仿射函数组合及梯度估计

对每个 $Q$，选取与其中心距离最小的点 $p_Q\in E$。定义
$$
 F(x)=
 \begin{cases}
 a(x),&x\in E,\\
 \displaystyle\sum_Q\phi_Q(x)L_{p_Q}(x),&x\notin E.
 \end{cases}
 \tag{25.5}
$$
外部的和局部有限，故那里光滑。为验证在 $E$ 上的可微性及梯度连续性，令 $p$ 是 $x\notin E$ 的一个最近点，记 $d=|x-p|$。对参与的每个块，$|x-p_Q|+|p_Q-p|\le C_n d$：立方体中心到 $x$ 的距离与其到 $E$ 的距离均不超过常数倍的 $d$。用 (25.1) 展开两个仿射函数之差，
$$
 L_{p_Q}(x)-L_p(x)
 =a(p_Q)-L_p(p_Q)+(g(p_Q)-g(p))\cdot(x-p_Q).
$$
故其绝对值至多 $C_n d\,\omega(C_n d)$，并且 $|g(p_Q)-g(p)|\le\omega(C_nd)$。当 $p_Q=p$ 时仿射函数差恰为零；否则将 (25.1) 用于该不同点对。结合单位分解及其梯度估计，得到
$$
 |F(x)-L_p(x)|\le C_nd\,\omega(C_n d),\qquad
 |\nabla F(x)-g(p)|\le C_n\omega(C_n d).
 \tag{25.6}
$$
第二式用到 $\sum_Q\nabla\phi_Q=0$：求导产生的 $\nabla\phi_Q$ 只乘 $L_{p_Q}(x)-L_p(x)$；尺度是 $d^{-1}$，与仿射函数差估计中的因子 $d$ 相消。该估计只在固定点 $x$ 上使用 $L_p(x)$，并不要求最近点选择映射可微。

对固定的 $x_0\in E$，当 $x\to x_0$，最近点 $p$ 满足 $|p-x_0|\le2|x-x_0|$。应用同样的仿射函数差估计，在 (25.6) 中将 $L_p$ 换成 $L_{x_0}$，得到 $F(x)-L_{x_0}(x)=o(|x-x_0|)$；若 $x$ 本身在 $E$，这是 (25.1) 直接给出的。故 $\nabla F(x_0)=g(x_0)$。(25.6) 结合 $g$ 在 $E$ 上的连续性，给出梯度在 $x_0$ 连续。于是定理得证。

## 25.4　Lipschitz 函数在大测度紧集上的一阶相合

**推论 25.2（大测度紧集上的一阶相合）。** 若 $f:\mathbb R^n\to\mathbb R$ Lipschitz，$K\subset\mathbb R^n$ 紧，$\varepsilon>0$，存在紧集 $E\subset K$ 与 $F\in C^1(\mathbb R^n)$，使 $|K\setminus E|<\varepsilon$，且在 $E$ 上 $F=f$、$\nabla F=Df$。

**证明。** 由[第二十四章](24_rademacher_differentiability_and_directional_uniformity.md)，$f$ 在一个满测度的可测点集 $D$ 上有梯度 $g=Df$；其各坐标可由可测差商的极限表示，故 $g$ 可测。下文使用《测度与积分》[第十九章的 Lusin 定理](../measure-and-integration/19_lusin_continuous_approximation_and_lp_density.md)。在这些点令
$$
 b_m(x)=\sup_{0<|h|<1/m}
       |f(x+h)-f(x)-g(x)\cdot h|/|h|.
$$
在每个固定 $x$ 可只取有理向量 $h$（余项商在 $h\ne0$ 连续），故 $b_m$ 在 $D$ 上可测，且在每个 $x\in D$ 处 $b_m(x)\downarrow0$。对每个 $j\ge1$ 选取 $m_j$，使 $K\cap D$ 中满足 $b_{m_j}>2^{-j}$ 的可微点测度小于 $\varepsilon 2^{-j-2}$，这是由测度对递减集的连续性。除去这些集合及不可微点后，记所得可测集为 $G\subset K\cap D$，则 $|K\setminus G|\le\sum_{j\ge1}\varepsilon2^{-j-2}=\varepsilon/4$，且在 $G$ 上 $b_{m_j}\le2^{-j}$，故一阶余项关于 $x$ 一致趋于零。由于 $G$ 的测度有限，再由 Lusin 定理取紧集 $E\subset G$，使 $|G\setminus E|<\varepsilon/2$ 且 $g|_E$ 连续。于是 $|K\setminus E|<\varepsilon$。取 $a=f|_E$；若 $E$ 非空，则 $g|_E$ 一致连续；对任意 $j$，当 $0<|p-q|<1/m_j$ 时，以 $x=q,h=p-q$ 使用 $b_{m_j}(q)\le2^{-j}$，即可控制 (25.1) 的第二项；第一项由紧集上的一致连续性控制。因此 (25.1) 成立。定理 25.1 完成构造。若取到的 $E$ 为空，结论是空数据的情形，直接取 $F=0$。$\square$

该推论保证在所选紧集上逐点保持函数值与导数，并不要求在其补集上同时逼近原函数的导数。闭集上延拓的原始论文见 [Whitney 的 1934 年论文](https://doi.org/10.1090/S0002-9947-1934-1501735-3)。

## 习题

<div data-mb-exercise="ch25-ex01">

**习题 25.1（有限点集的一阶数据延拓）。** 令 $E$ 是有限点集，给每点任意函数值和梯度。说明为什么 (25.1) 总成立，并另用一组互不相交的小球直接构造光滑延拓。

</div>

<div data-mb-exercise="ch25-ex02">

**习题 25.2（梯度连续而线性相容性失败）。** 取 $E=\{(0,0)\}\cup\{(1/j,0):j\ge1\}$，令 $a=0,g=(1,0)$。检查 (25.1) 中哪一项失败，并用原点的可微性直接证明不存在所求延拓。

</div>

<div data-mb-exercise="ch25-ex03">

**习题 25.3（绝对值函数的一阶一致延拓）。** 在 $K=[-1,1]^n$ 中取 $f(x)=|x_1|$。给定 $0<\eta<1$，手工构造一个全空间 $C^1$ 函数，在 $E=K\cap\{|x_1|\ge\eta\}$ 上同时同值同导，并算出丢掉的体积。

</div>

<div data-mb-exercise="ch25-ex04">

**习题 25.4（Whitney 立方体的尺度可比性）。** 若 $x$ 同处 $Q^+,P^+$，用 (25.3) 证明两者边长比受统一上下界控制。再指出 (25.4) 的商法则中哪两个事实共同保证 $|\nabla\phi_Q(x)|\le C_n/\ell(Q)$。

</div>

<div data-mb-exercise="ch25-ex05">

**习题 25.5（Hölder 相容模量下的估计）。** 假设 (25.1) 中 $\omega(r)\le M r^\gamma$，其中 $0<\gamma\le1$。对外部一点 $x$ 和最近点 $p$，证明 Whitney 构造有 $|\nabla F(x)-g(p)|\le C_{n,\gamma}M d(x,E)^\gamma$，并给出固定 $x_0\in E$ 附近对 $F(x)-L_{x_0}(x)$ 的速率。

</div>

[本章习题解答](SOLUTIONS.md#第二十五章)
