# 第二十七章　在一个点上加权，为什么只需改动再生核的一列

原来只按整段区间的均方误差拟合，现在还想让靠边的一次测量多占些分量。最直接的办法是在原测度上加一个点质量。这样每个多项式的范数都会受影响，却不必把整组正交基从头算过：对于任何固定次数，新旧内积的差只有一个取值方向。我们先靠再生式把这个方向找出来，再看几个不同的测量点怎样彼此牵制。

## 27.1　加一个点，两个变量的核如何一起更新

设 $\mu$ 为实线上有限的正测度，支撑包含在某个紧区间并有无限多个点，保证每个非零多项式的平方积分为正。令 $\mathcal P_n$ 为次数至多 $n$ 的实多项式，记首一正交多项式为 $P_j$，其平方范数为 $h_j>0$。将[第二十五章](25_legendre_projection_and_christoffel_kernel.md)的 Legendre 核推广为
$$
   K_n(x,y)=\sum_{j=0}^n\frac{P_j(x)P_j(y)}{h_j}.
 \tag{27.1}
$$
按正交基展开即得 $q(y)=\langle q,K_n(\cdot,y)\rangle_\mu$（$q\in\mathcal P_n$）。给定 $c\in\mathbb R$ 与 $\tau>0$，置 $\mu_\tau=\mu+\tau\delta_c$，其中 $\delta_c$ 是把全部单位质量集中在 $c$ 的测度。新内积比旧内积多了 $\tau q(c)r(c)$。

**定理 27.1（单点质量的核更新）。** 在同一空间 $\mathcal P_n$ 内，新再生核为
$$
 K_n^\tau(x,y)=K_n(x,y)
       -\frac{\tau K_n(x,c)K_n(c,y)}{1+\tau K_n(c,c)} .
 \tag{27.2}
$$

**证明。** 设右侧为 $G(x,y)$。在旧内积中与 $q$ 配对得到 $q(y)-\tau q(c)K_n(c,y)/(1+\tau K_n(c,c))$。但 $G(c,y)=K_n(c,y)/(1+\tau K_n(c,c))$，故新添的点质量给出的 $\tau q(c)G(c,y)$ 恰补回失去的项。于是 $G$ 给出新内积的再生式；在正定的有限维空间中，再生向量由该性质唯一确定。$\square$

在 $y=c$ 时，核的整列都被同一个标量缩放：
$$
 K_n^\tau(x,c)=\frac{K_n(x,c)}{1+\tau K_n(c,c)}.
$$
定义 $\Lambda_n(y)=\min_{q(y)=1,\ q\in\mathcal P_n}\|q\|_\mu^2$。由再生式与 Cauchy–Schwarz 知 $\Lambda_n(y)=1/K_n(y,y)$，达成者是归一化核 $K_n(\cdot,y)/K_n(y,y)$。特别地，
$$
    \Lambda_n^\tau(c)=\Lambda_n(c)+\tau .
 \tag{27.3}
$$
不仅最小值恰多 $\tau$，归一化最优多项式也不变：所有参加比较的候选都已在 $c$ 处取一，因此被加上同一项。

## 27.2　首一多项式只改它自己的低次部分

**命题 27.2（单点 Uvarov 公式）。** 对 $n\ge1$，新首一正交多项式及其平方范数为
$$
\begin{aligned}
 P_n^\tau(x)&=P_n(x)
    -\frac{\tau P_n(c)}{1+\tau K_{n-1}(c,c)}K_{n-1}(x,c),\\
 h_n^\tau&=h_n+\frac{\tau P_n(c)^2}{1+\tau K_{n-1}(c,c)}.
\end{aligned}
 \tag{27.4}
$$

**证明。** 首式减去的项次数至多 $n-1$，首项不变。记其右侧为 $Q(x)$，则 $Q(c)=P_n(c)/(1+\tau K_{n-1}(c,c))$。取低次 $q$，由 $P_n$ 的旧正交性及旧核再生式得
$$
 \langle Q,q\rangle_\mu=-\tau Q(c)q(c).
$$
新内积与 $q$ 配对恰为零，故 $Q=P_n^\tau$。求范数时用 $P_n^\tau-P_n$ 为低次，故
$$
 h_n^\tau=\langle P_n^\tau,P_n\rangle_{\mu_\tau}
           =h_n+\tau P_n^\tau(c)P_n(c),
$$
代入即得。次数零时不需要公式：首一常数仍为一，新范数是原质量再加 $\tau$。$\square$

由首式看出，若 $c$ 原本就是 $P_n$ 的根，这次更新甚至连该首一多项式都不动；但是同一测度下其他次数的多项式和核仍可能改变。公式的历史来源见 [Uvarov，The connection between systems of polynomials that are orthogonal with respect to different distribution functions（1969）](https://doi.org/10.1016/0041-5553(69)90124-4)。

**例 27.3（端上多放一点质量，平均位置会动）。** 取 $\mu$ 为 $[-1,1]$ 上的均匀概率测度，$P_1=x$、$K_0=1$。加 $\tau\delta_1$ 后，$P_1^\tau=x-\tau/(1+\tau)$。这与直接把新增质量并入加权平均一致；它没有把根直接搬到一，除非让新增权重趋于无穷。

## 27.3　多个点之间不是做几次互不相干的减法

在 $c_1,\ldots,c_m$ 分别加质量 $\tau_i>0$。记 $W=\operatorname{diag}(\tau_i)$，$G_{ij}=K_{n-1}(c_i,c_j)$，列向量 $k(x)$ 的第 $i$ 项是 $K_{n-1}(x,c_i)$，而 $p_i=P_n(c_i)$。

**命题 27.4（有限多个点的修正系数）。** 新首一正交多项式是 $P_n(x)-k(x)^{\mathsf T}d$，其中
$$
                  (W^{-1}+G)d=p .
 \tag{27.5}
$$

**证明。** 对任意列向量 $u$，$u^{\mathsf T}Gu$ 等于 $\sum_i u_iK_{n-1}(\cdot,c_i)$ 的旧平方范数，故 $G$ 半正定，$W^{-1}+G$ 正定并可逆。令 $Q=P_n-k^{\mathsf T}d$，则 $Q(c_i)$ 组成 $p-Gd=W^{-1}d$。用旧核再生式与任意低次 $q$ 配对，得到 $-\sum_i d_iq(c_i)$；新添的点质量贡献为 $\sum_i\tau_iQ(c_i)q(c_i)=\sum_i d_iq(c_i)$。两部分相消，因此 $Q$ 是新首一正交多项式。$\square$

式 (27.5) 的非对角项说明，一个点的修正也会改变其他点的取值。可以逐点应用 (27.4)，但下一次必须用上一步更新后的核；不能把用旧核作出的几次修正直接相加。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1（一次更新，再用新内积核对）。** 对 $[-1,1]$ 上的均匀概率测度，加单位点质量 $\delta_1$。求 $P_1^\tau$ 与 $h_1^\tau$，并直接检验新多项式与常数正交。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2（在新增点取一，与在别处取一）。** 仍取均匀概率测度，加 $(1/2)\delta_1$。设 $n=1$，求 $K_1^\tau(1,1)$、$K_1^\tau(0,0)$，及在 $1$ 取一的最小能量多项式与能量。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3（原来就在零点，哪一部分还会变）。** 证明若 $P_n(c)=0$，增加该点的正质量不改变这个首一多项式和其范数。对均匀概率测度加 $\tau\delta_0$，在 $n=1$ 时举出一个确实变了的核值。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4（无限重的点成为硬条件）。** 对固定 $n\ge1$ 与 $c$，求 $\tau\to\infty$ 时的 $P_n^\tau$。证明极限是在首一、次数 $n$ 且 $q(c)=0$ 的多项式中，唯一使旧范数最小的一个。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5（两个点的修正不是相加）。** 在 $[-1,1]$ 上的均匀概率测度中，同时加 $\delta_{-1}+\delta_1$。用 $P_2=x^2-1/3$、$K_1(x,y)=1+3xy$ 写出两点方程，求新首一二次多项式，并直接验它与常数正交。

</div>
