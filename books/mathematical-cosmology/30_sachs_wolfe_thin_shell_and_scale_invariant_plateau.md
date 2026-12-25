# 第三十章　空间里的尺度不变谱，为什么会在天球上画出一段平台

从暴胀留下的曲率扰动到望远镜看到的温度图，中间至少隔着两件事：最后散射处的温度和引力如何合成一个信号，三维波形又如何投影成天球上的角阶。把两步混在一起，很容易把「功率谱平坦」误读成每个 $C_\ell$ 一样大。本章先取最简单的 Sachs–Wolfe 大尺度模型，再精确算出薄壳的球 Bessel 积分。结果中的 $\ell(\ell+1)$ 不是为了把观测图画得平，而是全天天球投影本身留下的因子。

## 30.1　同一块引力势既改温度，也改光子的频率

用平直的线性扰动模型，把最后散射近似成共动半径 $\chi_*>0$ 的薄壳，取物质主导、增长绝热模，忽略各向异性应力和视线中后续的引力变化。在大于当时视界的波长上，两种 Newton 势相等并近似为常数；这里记为 $\Phi$。采用 Fourier 约定下的时间约束
$$
 k^2\Phi+3\mathcal H(\Phi'+\mathcal H\Phi)
 =-4\pi G a^2\bar\rho_m\delta_m
$$
及 $3\mathcal H^2=8\pi G a^2\bar\rho_m$，可见忽略 $k^2\Phi$ 后有 $\delta_m=-2\Phi$。这里撇号为共形时间导数，$\mathcal H=a'/a$。绝热条件 $\delta_\gamma/4=\delta_m/3$ 意味着发射处本征温度扰动 $\Theta_0=\delta_\gamma/4=-2\Phi/3$。引力红移项再加 $\Phi$，普通 Sachs–Wolfe 温度扰动为 $\Theta_0+\Phi=\Phi/3$。若选择物质主导大尺度上 $\Phi=3\mathcal R/5$ 的曲率符号约定，薄壳模型就是
$$
 \Theta(n)=\frac15\,\mathcal R(\chi_* n),\qquad n\in\mathbb S^2.
 \tag{30.1}
$$
换一种曲率整体符号约定，右边也可取负号，但温度自谱的 $1/25$ 不变。观测者处方向无关的温度偏置不是这里要测的角依赖。这个近似不包含光子速度的 Doppler 项、势随光路演化的积分项和有限厚度；[Sachs 与 Wolfe 的原始论文](https://articles.adsabs.harvard.edu/pdf/1967ApJ...147...73S)讨论了这些引力来源，[Seljak 与 Zaldarriaga](https://arxiv.org/abs/astro-ph/9603033)给出更完整的沿视线投影框架。我们只在数学上把 (30.1) 当作给定的理想观测模型。

## 30.2　从三维曲率功率到天球角功率

采用[第十二章](12_all_sky_radial_windows_and_spherical_bessel_spectra.md)的球谐归一化和三维 Fourier 约定。以 $P_{\mathcal R}(k)$ 表示有量纲的曲率功率谱，$\mathcal P_{\mathcal R}(k)=k^3P_{\mathcal R}(k)/(2\pi^2)$ 表示每单位 $\log k$ 的无量纲功率。对 $a_{\ell m}=\int_{\mathbb S^2}\Theta(n)\overline{Y_{\ell m}(n)}\,d\Omega(n)$，各向同性给出同一角阶各 $m$ 等方差；薄壳投影给
$$
 C_\ell=\mathbb E|a_{\ell m}|^2
 =\frac2\pi\int_0^\infty k^2 P_{\mathcal R}(k)
             \left[\frac{j_\ell(k\chi_*)}{5}\right]^2\,dk
 =\frac{4\pi}{25}\int_0^\infty \mathcal P_{\mathcal R}(k)\,
                   j_\ell(k\chi_*)^2\frac{dk}{k}.
 \tag{30.2}
$$
这里 $j_\ell$ 是球 Bessel 函数。最后一个 $dk/k$ 来自把谱改成每个对数波数区间的功率，不是把频谱随机换了一种记号。

若理想化令 $\mathcal P_{\mathcal R}(k)=A_s>0$ 对所有 $k>0$，三维点方差在两端都发散。因此先把谱限制于 $0<k_{\min}\le k\le k_{\max}<\infty$，再让截断去掉。对固定 $\ell\ge1$，$j_\ell(x)=O_\ell(x^\ell)$ 当 $x\downarrow0$，而 $j_\ell(x)=O_\ell(x^{-1})$ 当 $x\to\infty$，故 (30.2) 有有限极限。在共用一个谱随机测度的构造下，截断系数也因同一积分收敛而在均方中有极限。不能据此说所有角模态相加后有逐点有限方差；这里先固定角阶，且不为没有截断的单极 $\ell=0$ 赋有限值。

## 30.3　一个相邻阶积分，精确求出平台

**命题 30.1（球 Bessel 的薄壳积分）。** 对每个整数 $\ell\ge1$，
$$
 I_\ell:=\int_0^\infty j_\ell(x)^2\frac{dx}{x}
         =\frac{1}{2\ell(\ell+1)}.
 \tag{30.3}
$$

**证明。** 写 $B_\ell=\int_0^\infty j_\ell(x)j_{\ell+1}(x)\,dx$。它在两端均绝对收敛。用球 Bessel 的[导数递推式](https://dlmf.nist.gov/10.51)，
$$
 j_\ell'=\frac{\ell}{x}j_\ell-j_{\ell+1}
       =j_{\ell-1}-\frac{\ell+1}{x}j_\ell ,
$$
其中第二式用于 $\ell\ge1$。在 $\ell\ge1$ 时，积分 $\int_0^\infty j_\ell j_\ell'$ 的上下端均为零，因为 $j_\ell(0)=0$ 且无穷处衰减。两种写法分别给 $B_\ell=\ell I_\ell$ 和 $B_{\ell-1}=(\ell+1)I_\ell$。在 $\ell=0$ 仅用 $j_0'=-j_1$，由 $j_0(0)=1$ 得 $B_0=1/2$。于是 $B_\ell=\ell B_{\ell-1}/(\ell+1)=1/[2(\ell+1)]$，代回即得 (30.3)。$\square$

**定理 30.2（理想 Sachs–Wolfe 平台）。** 在 (30.1) 和截断去掉后的尺度不变谱下，对 $\ell\ge1$，
$$
 C_\ell=\frac{2\pi A_s}{25\,\ell(\ell+1)},\qquad
 \frac{\ell(\ell+1)C_\ell}{2\pi}=\frac{A_s}{25}.
 \tag{30.4}
$$
**证明。** 在 (30.2) 中令 $x=k\chi_*$，则 $dk/k=dx/x$，再应用 (30.3) 即得。$\square$

半径从式子消失，是因为没有可与 $\chi_*$ 比较的长度或波数尺度。同一角阶自谱的大小随 $\ell$ 衰减，不是 $C_\ell$ 本身保持平；在较大的角阶上，环带模式数的权重正好把这个衰减转成每对数角阶近似等功率。实际微波天空中这个近似只为足够大的角尺度提供基线：不能把理想模型对所有 $\ell$ 的恒等式延伸成实际温度的高角阶预测。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　投影的两个归一化系数。** 用第十二章的薄壳投影和 $P_{\mathcal R}=2\pi^2\mathcal P_{\mathcal R}/k^3$ 分别解释 (30.2) 的 $2/\pi$ 与 $4\pi/25$。若错把 $\mathcal P_{\mathcal R}$ 当成有量纲的 $P_{\mathcal R}$，积分的波数权重会发生什么变化？

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　从 $j_0$ 的端点算到前两阶。** 直接从 $j_0'=-j_1$ 求 $B_0$，接着计算 $I_1,I_2$。解释为什么不能通过同一递推给 $I_0$ 赋一个有限值。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　两端留着截断，会损失多少。** 对固定 $\ell\ge1$，说明从 (30.3) 删去 $x<\epsilon$ 与 $x>X$ 的两段时，误差分别为 $O_\ell(\epsilon^{2\ell})$ 和 $O_\ell(X^{-2})$。如何将它们换成波数截断误差？

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　给原初谱加一点斜率。** 设 $\mathcal P_{\mathcal R}(k)=A_s(k/k_*)^\alpha$，其中 $k_*>0$。对固定 $\ell\ge1$ 求 (30.2) 的收敛范围，写出半径 $\chi_*$ 如何进入归一化。证明上端的必要性时不要只用一个上界。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　删掉单极以后，还有逐点方差吗？** 采用 (30.4)，只保留 $1\le\ell\le N$，求任一方向的方差领先项。解释固定角阶单独有限与这项求和发散并不矛盾。

</div>

[查看习题解答](SOLUTIONS.md#第三十章)
