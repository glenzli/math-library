# 第八章　把平衡相关放在一段虚时间里，零频为何仍是例外

实时间的响应核告诉我们，刚施加一笔微扰后会发生什么。有些计算却只给一段虚时间上的平衡相关；这段曲线没有实时间的振荡，表面上很难看出吸收谱线去了哪里。把虚时间的一段接成周期并逐个读出傅里叶系数，就能得到实响应在离散虚频处的值。以前在零频上缺掉的那一项也会出现，但只出现于一个傅里叶系数里。

## 8.1 平衡条件将两条指数配成一组

沿用第四至六章的有限维设定：$H,B$ 自伴，$\beta>0$，$\rho=e^{-\beta H}/\operatorname{Tr}(e^{-\beta H})$。令 $\langle X\rangle=\operatorname{Tr}(\rho X)$，$B^\circ=B-\langle B\rangle I$。压到同一能级内的中心化块记为 $B_\parallel=\sum_E \Pi_E B^\circ\Pi_E$。定义
$$
C_B(\tau)=\operatorname{Tr}\!\left(\rho e^{\tau H}B^\circ e^{-\tau H}B^\circ\right),
\qquad 0\le\tau\le\beta .
\tag{8.1}
$$
这不是把一段新的实时演化当成热化；它是在原 Gibbs 态下定义的有限矩阵相关。

在能量基中，$C_B(\tau)=\sum_{j,k}p_j|B^\circ_{jk}|^2 e^{-\tau(E_k-E_j)}$，其中 $p_j=e^{-\beta E_j}/\operatorname{Tr}(e^{-\beta H})$。同能级项是常数 $V_\parallel=\operatorname{Tr}(\rho B_\parallel^2)$。对一对 $E_k-E_j=d>0$ 的能级，正反两项相加是
$$
|B_{jk}|^2\left(p_j e^{-d\tau}+p_k e^{d\tau}\right).
$$
用 $p_k=p_j e^{-\beta d}$，可看出 $\tau$ 换成 $\beta-\tau$ 两项互换，故 $C_B(\beta-\tau)=C_B(\tau)$。周期延拓在接缝处连续，但一般不光滑：接缝两侧的一阶导数未必相同。等能级项要保留整块，不能随便在某个基里只取对角元。

## 8.2 非零 Fourier 系数就是虚频响应

记 $\nu_n=2\pi n/\beta$（$n\in\mathbb Z$），采用**不除以 $\beta$** 的 Fourier 积分
$$
\widetilde C_n=\int_0^\beta e^{i\nu_n\tau} C_B(\tau)\,d\tau .
\tag{8.2}
$$
写 $g_d=\sum_{E_k-E_j=d}(p_j-p_k)|B_{jk}|^2$，沿用第六章的 $F(x)=\sum_{d>0}2d\,g_d/(d^2+x)$，其中 $F(0)$ 由该有限和延拓。

**定理 8.1（虚时系数与自响应的零频差）。**
$$
\widetilde C_n=
\begin{cases}
F(\nu_n^2)=\chi_{BB}(i|\nu_n|),&n\ne0,\\
F(0)+\beta V_\parallel=\chi^{\mathrm{eq}}_{BB},&n=0.
\end{cases}
\tag{8.3}
$$
非零整数 $n$ 的系数关于 $n$ 为偶函数、为实且非负。

**证明。** 常数部分 $V_\parallel$ 积分后只留在 $n=0$，贡献 $\beta V_\parallel$。对能量差 $d>0$ 的配对，用 $e^{i\nu_n\beta}=1$ 与详细平衡：
$$
\begin{aligned}
\int_0^\beta e^{i\nu_n\tau}
  (p_j e^{-d\tau}+p_k e^{d\tau})\,d\tau
&=\frac{p_j(1-e^{-\beta d})}{d-i\nu_n}
  +\frac{p_k(e^{\beta d}-1)}{d+i\nu_n}\\
&=(p_j-p_k)\frac{2d}{d^2+\nu_n^2}.
\end{aligned}
$$
乘 $|B_{jk}|^2$ 后按相等的 $d$ 汇总，得 $F(\nu_n^2)$，也适用于 $n=0$ 的跨能级项。由第四章的因果频域公式，$F(\nu_n^2)$ 在 $n\ne0$ 时是正虚轴处的响应；第五章式 (5.3) 说明加回常数块即是等温自响应。$\widetilde C_n$ 的其余性质直接来自 $g_d\ge0$ 与 $\nu_n^2$。

这里的 $\nu_n$ 是由周期 $\beta$ 给出的整数倍频率，通常称为玻色型 Matsubara 频率；本章采用有限自伴观测量的周期相关，不讨论反周期的费米相关或不同的 Green 函数符号约定。虚时间方法的来源可参看 [Matsubara 的论文](https://doi.org/10.1143/PTP.14.351)。即使能从所有非零点确定 $F$，也不能把 $\widetilde C_0$ 直接填成 $F(0)$；两者回答的是不同的零频问题。

## 8.3 一条曲线里可以同时有“有波动、无吸收”的部分

**例题 8.2（只在等能级空间内交换分量）。** 取 $H=\operatorname{diag}(0,d,d)$，$d>0$。令 $B$ 只有 $B_{23}=B_{32}=1$ 非零。虽然 $B$ 在所选基里没有任何对角元素，但两项都在同一个能级块内，故 $[H,B]=0$、$B_\parallel=B$。设激发态各自的概率为 $p_2=p_3$，则 $C_B(\tau)=2p_2$，所有非零 Fourier 系数为零，零系数是 $2\beta p_2$。这说明“矩阵非对角”不等于“跨能级”；块的划分才有物理和数学意义。

在一般情形，$C_B'(0+)=-\sum_{d>0}d\,g_d=-M_1/2$，$C_B'(\beta-)=+M_1/2$。因此只要存在正吸收权，周期延拓的接缝上就有导数跳跃。其高虚频行为 $\nu_n^2\widetilde C_n\to M_1$ 已可由 (8.3) 和第六章直接读出；也可以从接缝做两次分部积分来看为什么最先留下的是这个总量，而不是某一个峰的位置。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 取 $H=\operatorname{diag}(0,1)$、$\beta=\log 2$、$B=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，求 $C_B(\tau)$ 及所有 $\widetilde C_n$。零频系数是否比动力学零频响应多出一项？

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 保持练习 8.1 的 $H,\beta$，但取 $B=H$。求中心化方差及各系数，并解释为什么此时非零频率完全没有响应。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 给 $B$ 加任意自伴、与 $H$ 交换的 $D$。写出 $C_{B+D}(\tau)-C_B(\tau)$，判断它与 $\tau$ 是否有关，进而比较修改前后的非零虚频系数。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 对 $n\ne0$，不要直接对式 (8.3) 取高频极限；而是对 (8.2) 做两次分部积分，从接缝导数推出 $\nu_n^2\widetilde C_n\to M_1$。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 取 $H=\operatorname{diag}(0,1,1)$、$\beta=\log2$，令 $B$ 的非零元只有 $B_{12}=B_{21}=B_{23}=B_{32}=1$，矩阵下标从 $1$ 起。求 $C_B(\tau)$、$\widetilde C_0$ 和 $\chi^{\mathrm{dyn}}_{BB}$，并指出哪一组条目产生二者之差。

</div>
