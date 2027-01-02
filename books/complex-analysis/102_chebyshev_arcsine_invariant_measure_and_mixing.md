# 第一百零二章　Chebyshev Julia 区间的弧正弦不变测度与混合性

上一章研究了 $p(z)=z^2-2$ 在 Julia 区间上的周期点及拓扑动力学。本章进一步研究其测度动力学。利用与单位圆平方映射的半共轭，将圆周的归一化角度测度推前至区间，构造并证明弧正弦概率测度的不变性；再借助逆像平均估计建立连续观测量的相关收敛及连续模控制的定量界。

## 102.1 弧正弦概率测度

记 $p(x)=x^2-2$，其 Julia 集为 $J=[-2,2]$。令 $\pi(e^{i\theta})=2\cos\theta$，并令 $m$ 是 $S^1$ 上归一化的均匀角度测度，即积分写为 $(2\pi)^{-1}\int_0^{2\pi}d\theta$。定义推前测度 $\nu=\pi_*m$。其定义是对任意连续函数 $h$，

$$
\int_J h(x)\,d\nu(x)=\frac1{2\pi}\int_0^{2\pi}h(2\cos\theta)\,d\theta.
$$

两半圆由余弦对称性给出相同贡献，故右边也等于 $\frac1\pi\int_0^\pi h(2\cos\theta)\,d\theta$（此处的 $\pi$ 为圆周率，而非投影映射）。在 $(0,\pi)$ 内取 $x=2\cos\theta$，有 $dx=-2\sin\theta\,d\theta=-\sqrt{4-x^2}\,d\theta$，所以

$$
d\nu(x)=\frac{dx}{\pi\sqrt{4-x^2}}\qquad(-2<x<2).
$$

两端点没有原子，因为它们各自在单位圆上的原像均为单点，角度测度为零。所得密度在端点具有可积奇性，且推前测度的总质量为一。此分布称为区间上的弧正弦测度（又称反正弦测度，arcsine measure），它不同于区间上的均匀长度测度。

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

所以 $\nu$ 为 $p$ 在 Julia 集上的不变概率测度。若随机初值服从 $\nu$，则逐次应用 $p$ 后，各次迭代点具有相同的边缘分布，但这并不意味着不同时刻的随机变量相互独立，亦不能单凭不变性确定任一给定初值的轨道极限。

## 102.3 逆像平均与测度混合性

对两个连续的 $2\pi$ 周期函数 $G,H$，令 $M=2^n$，考虑相关积分

$$
C_n=\frac1{2\pi}\int_0^{2\pi}G(M\theta)H(\theta)\,d\theta.
$$

将 $\theta$ 的积分区间分成 $M$ 个长度 $2\pi/M$ 的小区间，在第 $j$ 段令 $\theta=(\varphi+2\pi j)/M$，可得

$$
C_n=\frac1{2\pi}\int_0^{2\pi}G(\varphi)(A_MH)(\varphi)\,d\varphi,\quad
(A_MH)(\varphi)=\frac1M\sum_{j=0}^{M-1}H\left(\frac{\varphi+2\pi j}{M}\right).
$$

$A_MH$ 表示各等长子区间中相同相对位置的采样平均。对 $0\le\varphi\le2\pi$，第 $j$ 个采样点位于第 $j$ 段的闭区间内。记 $\bar H=(2\pi)^{-1}\int_0^{2\pi}H$，并设 $\omega_H(\delta)$ 为角度距离不超过 $\delta$ 时两函数值之差的最大模。逐段比较采样值与相应段的积分平均，误差均不超过 $\omega_H(2\pi/M)$，因而有一致估计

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

这说明不变概率测度下连续观测量的混合性质，并可推出通常测度意义下的混合性。事实上，连续函数在紧实区间上的有限 Borel 测度 $\nu$ 的 $L^2(\nu)$ 中稠密；给定 $g,h\in L^2(\nu)$，分别取连续逼近 $g_j,h_j$。由测度不变性，$\|g\circ p^{\circ n}\|_2=\|g\|_2$。Cauchy–Schwarz 不等式给相关积分替换为连续逼近后的一致误差上界 $\|g-g_j\|_2\|h\|_2+\|g_j\|_2\|h-h_j\|_2$，且两个边缘积分的乘积亦由同一范数估计收敛。先令 $n\to\infty$，再令 $j\to\infty$，便得到上述相关极限对所有平方可积观测量成立。特别取 Borel 集的示性函数，得到 $\nu(p^{-n}(A)\cap B)\to\nu(A)\nu(B)$，即测度混合性。若 $h$ 的 Lipschitz 常数不超过 $L$，由于 $\theta\mapsto2\cos\theta$ 的 Lipschitz 常数至多二，得到 $\omega_H(\delta)\le2L\delta$，因此相关误差不超过

$$
\frac{4\pi L}{2^n}\|g\|_\infty.
$$

该定量误差界源于均匀角度采样的网格尺度，并不适用于任意多项式的 Julia 动力系统。

## 102.4 Chebyshev 多项式的正交性与精确相关

对整数 $k\ge0$，定义 $Q_k(x)=T_k(x/2)$，其中 $T_k$ 是 Chebyshev 多项式，满足 $T_k(\cos\theta)=\cos(k\theta)$。它们可以通过递推 $Q_0=1,Q_1=x/2$ 以及 $Q_{k+1}=xQ_k-Q_{k-1}$（$k\ge1$）直接定义。由弧正弦测度的角度表示，

$$
\int_J Q_k Q_\ell\,d\nu=
\begin{cases}
1,&k=\ell=0,\\
1/2,&k=\ell\ge1,\\
0,&k\ne\ell.
\end{cases}
$$

该式由恒等式 $\cos k\theta\cos\ell\theta=[\cos((k-\ell)\theta)+\cos((k+\ell)\theta)]/2$ 及非零整数频率余弦函数在一个完整周期上的平均为零得到。另一方面，由角度倍增关系有

$$
Q_k(p^{\circ n}(x))=Q_{2^n k}(x).
$$

因此当 $k,\ell\ge1$ 时，相关积分 $\int Q_k(p^{\circ n}x)Q_\ell(x)d\nu$ 仅当 $\ell=2^nk$ 时取值为 $1/2$，在其余各时刻均为零。对固定的两个正整数频率，当迭代次数充分大时相关积分恒为零；一般连续观测量的相关收敛性则由上一节的连续模估计给出。

## 102.5 习题

<div data-mb-exercise="ch102-ex01">

由归一化角度测度的推前定义，推导弧正弦测度的密度，证明其总质量为一且两端点均无原子。

</div>

<div data-mb-exercise="ch102-ex02">

直接用周期积分证明单位圆平方映射保持角度均匀测度，并由半共轭证明 $p_*\nu=\nu$。

</div>

<div data-mb-exercise="ch102-ex03">

从积分分段换元推导 $A_MH$ 公式，并用每个小段的连续模证明一致误差界 $\|A_MH-\bar H\|_\infty\le\omega_H(2\pi/M)$。

</div>

<div data-mb-exercise="ch102-ex04">

利用上一题证明 $p$ 在弧正弦测度下连续观测量的混合性质。若 $h$ 的 Lipschitz 常数为 $L$，求相应的相关误差上界。

</div>

<div data-mb-exercise="ch102-ex05">

计算 $\int_J x\,d\nu,\int_J x^2\,d\nu$，并求对 $n\ge0$ 的相关积分 $\int_J p^{\circ n}(x)x\,d\nu(x)$。用 Chebyshev 正交性说明结果。

</div>

[本章习题解答](SOLUTIONS.md#第一百零二章)
