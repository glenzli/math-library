# 第一百零二章　Chebyshev Julia 区间上的弧正弦测度与混合性

上一章借助角度倍增完整描述了 $p(z)=z^2-2$ 在 Julia 区间上的周期点和拓扑覆盖性质。但是拓扑覆盖还不能说明典型初值的概率分布如何变化。由于该多项式是单位圆平方映射在余弦坐标下的因子，可以直接将单位圆的均匀概率推前到区间，得到一个精确的不变概率测度。借助均匀角度上的逆像平均，还可以证明这个测度下连续观测量的相关性逐渐消失，并给出由连续模控制的定量估计。

## 102.1 弧正弦概率测度

记 $p(x)=x^2-2$，其 Julia 集为 $J=[-2,2]$。令 $\pi(e^{i\theta})=2\cos\theta$，并令 $m$ 是 $S^1$ 上归一化的均匀角度测度，即积分写为 $(2\pi)^{-1}\int_0^{2\pi}d\theta$。定义推前测度 $\nu=\pi_*m$。其定义是对任意连续函数 $h$，

$$
\int_J h(x)\,d\nu(x)=\frac1{2\pi}\int_0^{2\pi}h(2\cos\theta)\,d\theta.
$$

两半圆由余弦对称性给出相同贡献，故右边也等于 $\pi^{-1}\int_0^\pi h(2\cos\theta)d\theta$。在 $(0,\pi)$ 内取 $x=2\cos\theta$，有 $dx=-2\sin\theta\,d\theta=-\sqrt{4-x^2}\,d\theta$，所以

$$
d\nu(x)=\frac{dx}{\pi\sqrt{4-x^2}}\qquad(-2<x<2).
$$

两端点没有原子，因为各自的单位圆逆像为单点，角度测度为零。密度在端点有可积奇性，但作为推前测度，总质量恰为一。这一分布称为区间上的弧正弦测度。它不是区间的均匀长度测度；端点附近的概率密度较大。

## 102.2 不变性由半共轭传递

令 $D(w)=w^2$ 为单位圆平方映射。对任意连续 $H:S^1\to\mathbb R$，以角度参数计算

$$
\frac1{2\pi}\int_0^{2\pi}H(e^{2i\theta})\,d\theta
=\frac1{4\pi}\int_0^{4\pi}H(e^{i\varphi})\,d\varphi
=\frac1{2\pi}\int_0^{2\pi}H(e^{i\varphi})\,d\varphi.
$$

最后一步使用 $2\pi$ 周期性。这证明 $D_*m=m$（连续测试确定有限 Borel 概率）。由第101章半共轭 $p\circ\pi=\pi\circ D$，

$$
p_*\nu=p_*(\pi_*m)=\pi_*(D_*m)=\pi_*m=\nu.
$$

所以 $\nu$ 是 $p$ 在 Julia 集上的不变概率测度。换句话说，如果随机初值具有 $\nu$ 的分布，对它逐次应用 $p$ 后每个时刻的单点分布均不变。不过这尚未说明不同时刻之间的随机变量相互独立，也不表示一个给定初值的轨道具有某个具体极限。

## 102.3 逆像平均与连续观测的混合性

对两个连续的 $2\pi$ 周期函数 $G,H$，令 $M=2^n$，考虑相关积分

$$
C_n=\frac1{2\pi}\int_0^{2\pi}G(M\theta)H(\theta)\,d\theta.
$$

将 $\theta$ 的积分区间分成 $M$ 个长度 $2\pi/M$ 的小区间，在第 $j$ 段令 $\theta=(\varphi+2\pi j)/M$，可得

$$
C_n=\frac1{2\pi}\int_0^{2\pi}G(\varphi)(A_MH)(\varphi)\,d\varphi,\quad
(A_MH)(\varphi)=\frac1M\sum_{j=0}^{M-1}H\left(\frac{\varphi+2\pi j}{M}\right).
$$

$A_MH$ 是在各小段内选取同一个相对位置的均匀采样平均。对于 $0\le\varphi\le2\pi$，第 $j$ 个点确实在第 $j$ 段闭区间内。记 $\bar H=(2\pi)^{-1}\int_0^{2\pi}H$，令 $\omega_H(\delta)$ 为角度距离不超过 $\delta$ 时两函数值之差的最大模。对每段，将函数在该采样点的值与整段平均比较，误差不超过 $\omega_H(2\pi/M)$，因此统一有

$$
\|A_MH-\bar H\|_\infty\le\omega_H(2\pi/M).
$$

于是

$$
|C_n-\bar G\bar H|\le\|G\|_\infty\,\omega_H(2\pi/2^n)\longrightarrow0.
$$

对连续 $g,h:J\to\mathbb R$，取 $G(\theta)=g(2\cos\theta),H(\theta)=h(2\cos\theta)$，利用半共轭得到

$$
\int_J g(p^{\circ n}(x))h(x)\,d\nu(x)
\longrightarrow \left(\int_J g\,d\nu\right)\left(\int_J h\,d\nu\right).
$$

这说明不变概率测度下连续观测量的混合性质。若 $h$ 的 Lipschitz 常数不超过 $L$，由于 $\theta\mapsto2\cos\theta$ 的 Lipschitz 常数至多二，得到 $\omega_H(\delta)\le2L\delta$，因此相关误差不超过

$$
\frac{4\pi L}{2^n}\|g\|_\infty.
$$

这里定量速率来自均匀角度采样的网格大小，而不是假设一般的多项式 Julia 动力系统都有同样的速率。

## 102.4 Chebyshev 观测量的精确相关

对整数 $k\ge0$，定义 $Q_k(x)=T_k(x/2)$，其中 $T_k$ 是 Chebyshev 多项式，满足 $T_k(\cos\theta)=\cos(k\theta)$。它们可以通过递推 $Q_0=1,Q_1=x/2,Q_{k+1}=xQ_k-Q_{k-1}$ 直接定义。由弧正弦测度的角度表示，

$$
\int_J Q_k Q_\ell\,d\nu=
\begin{cases}
1,&k=\ell=0,\\
1/2,&k=\ell\ge1,\\
0,&k\ne\ell.
\end{cases}
$$

证明使用 $\cos k\theta\cos\ell\theta=[\cos((k-\ell)\theta)+\cos((k+\ell)\theta)]/2$ 以及非零整数频率的整周期平均为零。另一方面由角度倍增，

$$
Q_k(p^{\circ n}(x))=Q_{2^n k}(x).
$$

因此当 $k,\ell\ge1$ 时，$\int Q_k(p^{\circ n}x)Q_\ell(x)d\nu$ 仅在 $\ell=2^nk$ 时为 $1/2$，其他时刻恰为零。对固定的两个正整数频率，相关最终精确等于零。一般连续观测的相关收敛则由上一节的连续模估计给出。

## 102.5 习题

<div data-mb-exercise="ch102-ex01">

从角度均匀测度的推前定义推导弧正弦测度的密度，证明其总质量为一且端点没有原子。

</div>

<div data-mb-exercise="ch102-ex02">

直接用周期积分证明单位圆平方映射保持角度均匀测度，并由半共轭证明 $p_*\nu=\nu$。

</div>

<div data-mb-exercise="ch102-ex03">

从积分分段换元推导 $A_MH$ 公式，并用每个小段的连续模证明一致误差界 $\|A_MH-\bar H\|_\infty\le\omega_H(2\pi/M)$。

</div>

<div data-mb-exercise="ch102-ex04">

利用上一题证明 $p$ 在弧正弦测度下连续观测的混合性质。若 $h$ 的 Lipschitz 常数为 $L$，求一个具体相关误差上界。

</div>

<div data-mb-exercise="ch102-ex05">

计算 $\int_J x\,d\nu,\int_J x^2\,d\nu$，并求对 $n\ge0$ 的相关积分 $\int_J p^{\circ n}(x)x\,d\nu(x)$。用 Chebyshev 正交性说明结果。

</div>

[本章习题解答](SOLUTIONS.md#第一百零二章)
