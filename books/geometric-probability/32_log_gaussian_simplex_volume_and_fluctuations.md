# 第三十二章　高斯单纯形体积取对数后，为什么只波动到对数尺度

高维的高斯单纯形体积是很多正随机长度的乘积，直接看体积，少数大值会明显拉动均值。取对数后，独立因子变成独立加项，而且自由度越高的长度相对越稳。方差因此不是每维加一个常数，而是大致加上该维数的倒数。本章算出这个对数方差，并证明扣掉合适的确定性尺度后有正态极限。

## 32.1 从 Gamma 积分算出对数的方差和四阶矩

令 $Z_k=\log\chi_k$，其中 $\chi_k$ 如[上一章](31_gaussian_simplex_volumes_and_chi_products.md)。记 $\psi(a)=(\log\Gamma)'(a)$，并记 $\psi_j(a)=\frac{d^j}{da^j}\psi(a)$。由幂矩公式，$Z_k$ 在零点附近的对数矩母函数为
$$
K_k(s)=\log\mathbb E e^{s Z_k}=\frac{s}{2}\log2+\log\Gamma(k/2+s/2)-\log\Gamma(k/2).
$$
对零点求导，令 $a=k/2$，得到
$$
\mathbb EZ_k=\tfrac12(\log2+\psi(a)),\quad
\operatorname{Var}(Z_k)=\tfrac14\psi_1(a),\quad
K_k^{(4)}(0)=\tfrac1{16}\psi_3(a).
\tag{32.1}
$$

下面要用的级数为
$$
\psi_1(a)=\sum_{j=0}^\infty(a+j)^{-2},\qquad
\psi_3(a)=6\sum_{j=0}^\infty(a+j)^{-4}\qquad(a>0).
\tag{32.2}
$$
可从 Euler 极限推导：由积分分部及 $x=Ns$，有
$$
\frac{N!N^a}{a(a+1)\cdots(a+N)}
=\int_0^N x^{a-1}(1-x/N)^N\,dx .
$$
被积式趋于 $x^{a-1}e^{-x}$。对 $a$ 的紧正区间，逐次求至四阶导数只增加 $\log x$ 的因子，且 $(1-x/N)^N\le e^{-x}$，因此这些积分及其所需导数由支配收敛收敛到 Gamma 积分相应的导数。对左边取对数再求二阶和四阶，便得到 (32.2)。

用单调积分比较 $a^{-1}\le\psi_1(a)\le a^{-1}+a^{-2}$，且 $\psi_3(a)\le6(a^{-4}+\frac13 a^{-3})$。由矩母函数在零点展开，中心四阶矩等于四阶累积量加三倍的方差平方，因此
$$
\operatorname{Var}(Z_k)=\frac1{2k}+O(k^{-2}),\qquad
\mathbb E|Z_k-\mathbb EZ_k|^4=O(k^{-2}).
\tag{32.3}
$$
这个衰减使总体方差能慢慢发散，而四阶矩之和却保持有界。

## 32.2 场景尺寸扩大时，怎样缩放对数体积

令 $L_d=\log V_d$，$m_d=\mathbb E L_d$，$s_d^2=\operatorname{Var}(L_d)$。由独立分解得
$$
m_d=\tfrac12\log(d+1)-\log(d!)+\tfrac12\sum_{k=1}^d(\log2+\psi(k/2)),\qquad
s_d^2=\tfrac14\sum_{k=1}^d\psi_1(k/2)=\tfrac12\log d+O(1).
\tag{32.4}
$$

**定理 32.1（高斯单纯形的对数中心极限）。** 当 $d\to\infty$，
$$
\frac{L_d-m_d}{s_d}\ \xrightarrow{\rm law}\ N(0,1).
\tag{32.5}
$$
也可以将 (32.5) 的分子改为 $L_d+\tfrac12\log(d!)$，分母改为 $\sqrt{\tfrac12\log d}$。

**证明。** 由 (31.2)，中心化的 $L_d$ 在分布上是独立变量 $Z_k-\mathbb EZ_k$ 的和。式 (32.3) 给 Lyapunov 四阶比
$$
\frac{1}{s_d^4}\sum_{k=1}^d\mathbb E|Z_k-\mathbb EZ_k|^4
\le \frac{C\sum_{k\ge1} k^{-2}}{s_d^4}\longrightarrow 0.
$$
因此 Lyapunov 中心极限定理适用。这里不要求每个 $Z_k$ 自己近似正态，甚至自由度一的项也一直存在，只是它贡献的方差在总方差中的比例变小。

为化简中心，考虑 $f(x)=(a+x)^{-2}$。将 (32.2) 的和与其积分比较，用每个单位区间的梯形公式。单区间误差可由该区间上 $|f''|$ 的最大值乘一个统一常数控制，求和给 $O(a^{-3})$。端点项为 $1/(2a^2)$，于是
$$
\psi_1(a)=\frac1a+\frac1{2a^2}+O(a^{-3}) \quad(a\to\infty).
$$
又因为 $\log\Gamma$ 凸，且 $\log\Gamma(a+1)-\log\Gamma(a)=\log a$，对 $a>1$ 有 $\log(a-1)\le\psi(a)\le\log a$，故 $\psi(a)-\log a\to0$。积分 $\psi_1(a)-1/a$ 到无穷远，得到 $\psi(a)=\log a-\frac1{2a}+O(a^{-2})$。将它代入 (32.4)，
$$
m_d=-\tfrac12\log(d!)+\tfrac12\log(d+1)-\tfrac12\sum_{k=1}^d\frac1k+O(1)
=-\tfrac12\log(d!)+O(1).
$$
最后两项之差有界。中心误差 $O(1)$ 除以发散的 $s_d$ 后趋零，而 $s_d/\sqrt{(\log d)/2}\to1$，故改中心、改尺度都不影响极限。

结论说的是标准化**对数**体积的分布，而不是将原体积除以均值后会以高概率接近一。前一章的幂矩对原始体积有效；两种尺度回答的是不同问题。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 从 (32.2) 计算 $d=2$ 时的 $\operatorname{Var}(L_2)$，可用 $\sum_{j\ge1}j^{-2}=\pi^2/6$。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 证明 $\sum_{k\ge n}\mathbb E|Z_k-\mathbb EZ_k|^4=O(1/n)$，区分四阶累积量与中心四阶矩各自的量级。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 若维数为 $d$ 时使用任意确定的正定协方差 $\Sigma_d$，求使 (32.5) 保持成立的中心修正。对奇异协方差为何不能进行同样的对数中心化？

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 由 (31.3) 的一阶矩和 Stirling 公式，证明 $\mathbb EV_d\,\sqrt{d!}\sim(2/\pi)^{1/4}d^{1/4}$。比较 $\log\mathbb EV_d$ 与 $\mathbb E\log V_d$ 的差。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 对练习 31.5 的 $k_d$ 维高斯单纯形，设 $k_d=\lfloor\rho d\rfloor$，$0<\rho<1$。用对数体积分解证明，其对数方差趋向 $-\frac12\log(1-\rho)$，并证明减去精确均值后的正态极限。这次为什么不需要用发散的 $\sqrt{\log d}$ 作分母？

</div>
