# 第二十七章　Young 测度的紧性与 Dirac 判据

弱收敛通常不能确定非线性函数作用于原序列后的极限，特别是不能直接刻画快速振荡序列的取值分布。Young 测度用与空间位置相关的概率核表示连续非线性测试函数的弱星极限。本章在取值域为紧集的条件下证明这类概率核的存在性，并给出依测度收敛的 Dirac 判据。

## 27.1 紧值域上的 Young 测度存在性

设 $\Omega\subset\mathbb R^d$ 有有限 Lebesgue 测度，$K\subset\mathbb R^m$ 非空且紧。设 $u_j:\Omega\to K$ 可测。所谓一个概率核 $x\mapsto\nu_x$，这里指 $\nu_x$ 是 $K$ 上的 Radon 概率，且对每个 Borel 集 $B\subset K$，$x\mapsto\nu_x(B)$ 可测。若一个子列使任意 $\Phi\in C(K)$ 都满足
$$
       \Phi(u_{j_k})\overset{*}{\rightharpoonup}
                     \langle\nu_x,\Phi\rangle
       :=\int_K\Phi(z)\,d\nu_x(z)\qquad\text{于 }L^\infty(\Omega),
 \tag{27.1}
$$
我们称该子列产生此 Young 测度。这一弱星收敛指关于每个测试函数 $\psi\in L^1(\Omega)$ 的积分配对收敛。

**定理 27.1（紧值域的 Young 测度紧性）。** 任一上述序列都存在一个满足 (27.1) 的子列。沿给定子列，概率核在几乎处处意义下由这些弱星极限唯一确定。

**证明。** 在 $C(K)$ 中取包含常数一的可数稠密有理向量子空间 $\mathscr A$，例如有理系数多项式在 $K$ 上的限制，由 Stone–Weierstrass 定理一致稠密。对每个 $P\in\mathscr A$，函数 $P(u_j)$ 的 $L^\infty$ 范数不超过 $\|P\|_\infty$。$L^1(\Omega)$ 可分，故这些有界球的弱星拓扑可度量，Banach–Alaoglu 定理蕴含弱星序列紧性。对 $\mathscr A$ 可数次取子列并取对角子列，使每个 $P(u_{j_k})$ 都弱星趋于某个 $F_P\in L^\infty$。

这些极限继承有理线性关系、$F_1=1$、$\|F_P\|_\infty\le\|P\|_\infty$，以及 $P\ge0$ 时 $F_P\ge0$；最后一条用非负的 $L^1$ 测试即可看出。因全部关系和条件只有可数多条，可以只删去一个零测集，使它们在每个剩余的 $x$ 处同时成立。于是 $P\mapsto F_P(x)$ 是范数不超过一的有理线性泛函，唯一延拓为 $C(K)$ 上的连续实线性泛函。这个泛函仍正：若 $\Phi\ge0$，用 $P$ 一致逼近 $\Phi$，再给 $P$ 加一个趋零的正有理常数，使其非负。由 Riesz 表示，此泛函由一份概率 $\nu_x$ 给出。被删去的点可任意放一个固定概率。

对任意 $\Phi\in C(K)$，积分值由一致逼近函数对应的 $F_P$ 的逐点极限确定，故可测。对开集 $U\subset K$，用 $\min(1,n\,\operatorname{dist}(z,K\setminus U))$ 从下逼近 $\mathbf1_U$（$U=K$ 直接用常数一），可知 $\nu_x(U)$ 可测。使概率核取值可测的集合构成对补集及可数不交并封闭的类；开集对有限交封闭且生成 Borel σ 代数，故由单调类判据得到整个概率核的可测性。最后对任意连续 $\Phi$ 先以 $\mathscr A$ 中的函数作一致逼近；与测试函数 $\psi$ 的积分配对误差在序列端和概率测度端均不超过 $\|\psi\|_1\|\Phi-P\|_\infty$，故弱星收敛从 $\mathscr A$ 推广至 $\Phi$。唯一性可通过比较可数稠密函数族，在一个共同的零测集之外应用 Riesz 表示的唯一性得到。$\square$

## 27.2 依测度收敛的 Dirac 判据

**命题 27.2（Dirac 判据）。** 设 $u_j$ 产生 $\nu_x$。则 $\nu_x$ 几乎处处为一个 Dirac 点质量，当且仅当 $u_j$ 依测度收敛到某个 $K$ 值可测函数 $u$。发生时 $u_j\to u$ 于每个 $L^r(\Omega)$，$1\le r<\infty$，且 $\nu_x=\delta_{u(x)}$ 几乎处处。

**证明。** 若 $\nu_x$ 几乎处处为点质量，其重心的各坐标由核的可测性可知可测。重心在点质量处就是该点的位置，故几乎处处落在 $K$；在重心不属于 $K$ 的可测零集上换成一个固定的 $K$ 中的点，得到 $K$ 值可测函数 $u$。对坐标函数用 (27.1)，得到 $u_j\rightharpoonup u$ 于 $L^2$（因为在有限域上 $L^2\subset L^1$）。再对 $\Phi(z)=|z|^2$ 用常数测试，得到 $\|u_j\|_2^2\to\|u\|_2^2$。展开差的平方范数，即知 $L^2$ 强收敛，故依测度收敛。由于序列统一有界，依测度收敛又推出每个有限 $L^r$ 收敛：将积分分为差小于 $\epsilon$ 的区域和其补集，分别用 $\epsilon^r$ 和统一上界估计被积函数，后一区域测度趋零。

反之，若 $u_j$ 依测度趋于 $u$，连续 $\Phi$ 在紧集上一致连续，故 $\Phi(u_j)$ 依测度趋于 $\Phi(u)$ 且统一有界。先对有界测试用 $L^1$ 收敛，再对一般 $L^1$ 测试函数作截断逼近，即得相同的弱星极限。由核的唯一性，$\nu_x=\delta_{u(x)}$。$\square$

## 27.3 周期振荡序列产生的两点 Young 测度

在 $(0,1)$ 上，取 $0<\theta<1$，令 $u_j(x)=\mathbf 1_{\{\{jx\}<\theta\}}$，其中 $\{t\}$ 为小数部分。每个长度 $1/j$ 的格子里，一的比例都是 $\theta$。对 $\psi\in C([0,1])$，在每个格子以固定点处的 $\psi$ 值代替该单元内的函数值，误差受 $\psi$ 的一致连续性控制，总体趋零；主项由比例 $\theta$ 的 Riemann 和给出。再用连续函数在 $L^1$ 的稠密性，得到 $u_j\overset{*}{\rightharpoonup}\theta$。对任意连续 $\Phi$，
$$
       \Phi(u_j)=\Phi(0)+(\Phi(1)-\Phi(0))u_j .
$$
所以产生的核恒为 $(1-\theta)\delta_0+\theta\delta_1$，而不是 $\delta_\theta$。特别地，平方的弱极限是 $\theta$，不是弱极限的平方 $\theta^2$。原序列的弱极限仅给出 Young 测度的重心，通常不能确定概率测度本身。

历史来源可参见 [Ball 的原始 Young 测度论文](https://indico.ictp.it/event/a02174/contribution/12/material/0/0.pdf)。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1** 对 $u_j(x)=x^j$、$x\in(0,1)$，求其 Young 测度。验证在闭包的点 $x=1$ 取值不同不会影响几乎处处确定的核。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2** 设 $u_j(x)=(\cos(2\pi jx),\sin(2\pi jx))$，$x\in(0,1)$。证明产生的核是常值的圆周均匀概率，并求 $u_j$ 的弱极限及 $|u_j|^2$ 的弱极限。该序列是否依测度收敛？

</div>

<div data-mb-exercise="ch27-ex03">

**27.3** 若 $u_j$ 产生 $\nu_x$，且 $\int_\Omega\langle\nu_x,|z|^2\rangle=\int_\Omega|\langle\nu_x,z\rangle|^2$，证明它强收敛。证明这一积分等式蕴含概率核几乎处处为 Dirac 测度。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4** 给定可测 $p:(0,1)\to[0,1]$，在每个长度 $1/j$ 的格子内，计算 $p$ 的平均值，令该单元左端相应比例的子区间上的函数值为一，其余赋值零。证明所得序列产生 $\nu_x=(1-p(x))\delta_0+p(x)\delta_1$。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5** 取 $K=\{-1,0,1\}$。证明对任意 $K$ 上的概率，仅知道重心不能确定它，但知道一、二阶矩已足以确定全部质量。由此说明怎样检查某个生成序列的核是否唯一而无须逐个计算连续测试函数的极限。

</div>

[本章习题解答](SOLUTIONS.md#第二十七章)
