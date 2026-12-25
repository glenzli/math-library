# 第一百九十五章 迭代 Tikhonov 怎样突破一次正则化的偏差阶

普通二次 Tikhonov 在源条件 $x^\dagger=A^TAw$ 下可以获得参数平方量级的偏差界。但当真实解的谱系数衰减得更快时，普通滤波的偏差未必随这种平滑性继续改善。迭代 Tikhonov 使用固定的正则化线性算子，反复修正原正规方程残差，从而把滤波残余因子提升为高次幂。它揭示了正则化方法能够利用的源阶为什么有上限，以及如何通过更高阶的滤波突破这一限制。

## 195.1 固定正则化算子的迭代修正

设 $A\in\mathbb R^{m\times n}$、$G=A^TA$，精确数据 $b=Ax^\dagger$、$x^\dagger\in\operatorname{ran}A^T$，观测 $b^\delta=b+h$、$\|h\|_2\le\delta$。本章用 $\mu>0$ 作为正规矩阵的正则化参数（等于第190章 $\lambda^2$），取 $x_0^\delta=0$，定义

$$
x_j^\delta=x_{j-1}^\delta+(G+\mu I)^{-1}A^T(b^\delta-Ax_{j-1}^\delta)
\quad(j\ge1).
$$

等价地，每次求同一个正定算子的线性系统 $(G+\mu I)x_j^\delta=A^Tb^\delta+\mu x_{j-1}^\delta$。因此可以复用一次分解或同一线性预条件器。第一次迭代就是普通 Tikhonov 解，而后续迭代在上一步向量的基础上继续追踪原正规方程。

设 $\sigma_i>0$ 是 $A$ 的正奇异值、$u_i,v_i$ 为相应单位奇异向量，令 $t_i=\sigma_i^2$。第 $i$ 个右分量满足递推

$$
c_{i,j}=\frac{\sigma_i u_i^Tb^\delta+\mu c_{i,j-1}}{t_i+\mu}.
$$

由几何级数解得迭代 $k$ 次后

$$
x_k^\delta=\sum_i
\frac{1-(\mu/(t_i+\mu))^k}{\sigma_i}
(u_i^Tb^\delta)v_i .
$$

原逆的残余滤波因子是 $r_{\mu,k}(t)=(\mu/(t+\mu))^k$。与普通正则化的一次幂相比，其 $k$ 次幂在较大的 $t$ 方向消除偏差更快。正则化迭代次数 $k$ 与正则化参数 $\mu$ 共同控制噪声与偏差；不能在固定带噪数据下仅靠无限增加 $k$ 获得更好恢复。

## 195.2 迭代次数提高可利用的源阶

假定源条件 $x^\dagger=G^\nu w$、$\nu>0$、$\|w\|_2\le M$。记 $x_k^0$ 是精确数据下同一迭代，则

$$
x_k^0-x^\dagger=-r_{\mu,k}(G)G^\nu w .
$$

故偏差范数至多 $M\sup_{0<t\le\|A\|_2^2}t^\nu(\mu/(t+\mu))^k$。令 $z=t/\mu$，对 $0<\nu<k$，函数 $z^\nu/(1+z)^k$ 在 $z>0$ 的对数导数为 $\nu/z-k/(1+z)$，唯一极大点是 $z=\nu/(k-\nu)$，最大值为

$$
C_{\nu,k}=\frac{\nu^\nu(k-\nu)^{k-\nu}}{k^k}.
$$

当 $\nu=k$ 时，函数 $[z/(1+z)]^k$ 单调增且上确界为1，定义 $C_{k,k}=1$。因此对 $0<\nu\le k$，

$$
\|x_k^0-x^\dagger\|_2\le M C_{\nu,k}\mu^\nu .
$$

若 $\nu>k$，$t^{\nu}(\mu/(t+\mu))^k\le t^{\nu-k}\mu^k\le\|A\|_2^{2(\nu-k)}\mu^k$，只给 $k$ 阶的通用偏差界。并且该限制不是简单估计造成的：取任何固定的正谱值 $t_0$、源向量沿相应单位特征向量 $v$，$x^\dagger=t_0^\nu v$，则精确数据偏差恰为

$$
t_0^\nu\left(\frac{\mu}{t_0+\mu}\right)^k
\sim t_0^{\nu-k}\mu^k\quad(\mu\downarrow0).
$$

所以在固定 $k$ 时，即使源阶 $\nu>k$，也不能普遍得到 $O(\mu^\nu)$ 的偏差。普通 Tikhonov 对应 $k=1$，最多利用一阶源条件；多次迭代则可提高到 $k$ 阶。这里的“饱和”具体指这一族滤波的精确数据偏差阶，而非未经额外证明的所有带噪最优误差下界。

## 195.3 噪声与源阶的统一参数平衡

在任意 $t>0$ 上，令 $q=\mu/(t+\mu)\in(0,1)$，则

$$
0\le1-q^k\le\min(k(1-q),1)\le\min(kt/\mu,1).
$$

因此数据到解的标量滤波增益满足

$$
\frac{1-q^k}{\sqrt t}\le\min(k\sqrt t/\mu,1/\sqrt t)\le\sqrt{k/\mu}.
$$

所以 $\|x_k^\delta-x_k^0\|_2\le\delta\sqrt{k/\mu}$。与第193章的 Landweber 一样，增加迭代次数提高噪声放大上界；固定 $k$ 再减小正则化参数也会提高该界。

**命题（固定阶数的迭代 Tikhonov 总误差）。** 在 $0<\nu\le k$ 的源条件下，$k\ge1$ 固定时，

$$
\|x_k^\delta-x^\dagger\|_2\le M C_{\nu,k}\mu^\nu+\delta\sqrt{k/\mu}.
$$

证明由上一偏差与噪声两界相加。若 $M,\delta>0$，可取 $\mu=(\delta/M)^{2/(2\nu+1)}$，得到

$$
\|x_k^\delta-x^\dagger\|_2
\le(C_{\nu,k}+\sqrt k)M^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}.
$$

这一参数选择将两个主要误差量级平衡；由第191章的两点不可辨识性论证，在谱点处于平衡尺度附近的矩阵族中，误差指数有明确的噪声与源球限制。固定 $k<\nu$ 时，则只能在这里利用至多 $k$ 阶的偏差，不能把较高源阶自动代入次幂为 $k$ 的滤波公式。

## 195.4 每次线性求解误差怎样累积

实际计算得到 $\widehat x_0=0$、近似序列 $\widehat x_j$，定义线性系统残差 $e_j$ 为

$$
(G+\mu I)\widehat x_j=A^Tb^\delta+\mu\widehat x_{j-1}+e_j,
\qquad\|e_j\|_2\le\eta_j .
$$

令 $d_j=\widehat x_j-x_j^\delta$，减去精确迭代关系有

$$
d_j=\mu(G+\mu I)^{-1}d_{j-1}+(G+\mu I)^{-1}e_j .
$$

由于 $G\succeq0$，两个算子范数至多 1 和 $1/\mu$，且 $d_0=0$，故

$$
\|d_k\|_2\le\frac1\mu\sum_{j=1}^k\eta_j .
$$

这个线性求解误差预算应加入第195.3节的总误差，不应把近似迭代当成精确谱滤波结果。如果所有残差向量均已认证属于 $\operatorname{ran}A^T$，误差从0开始亦始终属于该空间；若另外知道最小正奇异值下界 $s_*>0$，可用 $q_*=\mu/(s_*^2+\mu)<1$ 替换第一个算子范数1、用 $(s_*^2+\mu)^{-1}$ 替换第二个范数 $1/\mu$，于是

$$
\|d_k\|_2\le\frac1{s_*^2+\mu}\sum_{j=1}^k q_*^{k-j}\eta_j .
$$

两种误差预算的区别来自零空间方向是否被控制，而不是正则化系数能否任意缩小。

## 习题

<div data-mb-exercise="ch195-ex01">

取 $A=\operatorname{diag}(2,1)$、精确数据 $b=(2,1)^T$、$\mu=1$。分别求普通 Tikhonov 解及两次迭代 Tikhonov 解，并比较它们相对精确真解的偏差。

</div>

<div data-mb-exercise="ch195-ex02">

在 $\nu=1,k=2$ 时，直接求 $\sup_{z\ge0}z/(1+z)^2$，并写出对应源条件偏差上界。

</div>

<div data-mb-exercise="ch195-ex03">

取一维矩阵 $A=[1]$，源阶 $\nu=3$、$w=1$、$k=2$。计算精确偏差并证明它不是 $O(\mu^3)$，而是恰具二阶量级。

</div>

<div data-mb-exercise="ch195-ex04">

当 $\mu=0.01,k=4,\delta=0.001$、$\nu=2,M=1$ 时，计算统一偏差与噪声上界及其和。

</div>

<div data-mb-exercise="ch195-ex05">

若 $\mu=0.005,k=5$，每次线性残差不超过 $10^{-6}$，求通用迭代误差预算。若另有已认证 $s_*=0.1$ 且所有线性残差均处于 $\operatorname{ran}A^T$，求利用几何衰减的改进预算。

</div>

[本章习题解答](SOLUTIONS.md#第一百九十五章)
