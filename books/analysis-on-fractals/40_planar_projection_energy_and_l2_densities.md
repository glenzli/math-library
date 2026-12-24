# 第四十章　同一份平面分形转过不同角度，哪些投影几乎必然变得有长度

把两条中三分 Cantor 集垂直相乘，沿坐标轴照出的影子仍然是 Cantor 集，沿对角线照出的影子却已经是区间。上一章还表明后一种影子的自然概率分布是奇异的。因此单凭一张投影图像不能判断影子是否有长度，更不能判断质量是否具有密度。本章从点对距离出发，把各个方向上缩短的距离平均起来。这样不仅得到多数方向的 Hausdorff 维数下界，还能在能量足够有限时，直接找到平方可积的投影密度；两个结论都不要求投影方向彼此独立。

## 40.1 一个向量在多少方向上几乎投成零

设 $K$ 为 $\mathbb R^2$ 中紧集，$\mu$ 为 $K$ 上有限正 Borel 测度。角度 $\theta$ 在 $[0,\pi)$ 上按概率测度 $d\eta=d\theta/\pi$ 分布。令 $e_\theta=(\cos\theta,\sin\theta)$，$\pi_\theta(x)=x\cdot e_\theta$，记 $\nu_\theta=(\pi_\theta)_*\mu$。方向和反方向只差一维坐标的变号，因此半圆已经包括所有投影线。

对于非零向量 $v$，长为 $R=\lvert v\rvert$，相对于该向量转动角坐标，$\lvert\pi_\theta(v)\rvert$ 与 $R\lvert\cos\theta\rvert$ 同分布。因此对 $a\ge0$，

$$
\eta\{\theta:\lvert\pi_\theta(v)\rvert\le a\}
=\frac{2}{\pi}\arcsin\min(1,a/R)
\le\min(1,a/R).
\tag{40.1}
$$

最后一个不等式来自 $\arcsin b\le \pi b/2$（$0\le b\le1$ 上凸函数位于端点连线以下）。特别地，当两点实际相距很远而允许的投影差很小时，接近重合的方向集合只占相应长度比例。

给定 $0<s<1$，直接积分还得到

$$
\int\lvert\pi_\theta(v)\rvert^{-s}\,d\eta(\theta)
=C_sR^{-s},\qquad
C_s=\frac{2}{\pi}\int_0^{\pi/2}\cos^{-s}u\,du.
\tag{40.2}
$$

接近 $\pi/2$ 时余弦和到端点的距离同阶，因此 $C_s<\infty$。若把 $s$ 增大到一，这个角积分发散：危险方向虽然少，却给逆距离贡献过大。此处的指数限制来自投影目标只有一维，而非原平面集自身的维数。

## 40.2 有限点对能量保证投影维数

对有限正测度 $\lambda$ 定义 Riesz 能量

$$
I_s(\lambda)=\iint\lvert x-y\rvert^{-s}\,d\lambda(x)d\lambda(y),
\qquad s>0,
$$

核在对角线上取 $+\infty$。有限能量排除原子。利用推前定义和非负积分的 Tonelli 定理，式 (40.2) 给出

$$
\boxed{\int I_s(\nu_\theta)\,d\eta(\theta)=C_s I_s(\mu)}
\qquad(0<s<1).
\tag{40.3}
$$

假定 $\mu$ 非零且右边有限，则几乎每个方向上 $\nu_\theta$ 非零并有有限 $s$ 能量。为说明这意味着什么，记 $U_s^\lambda(x)=\int\lvert x-y\rvert^{-s}\,d\lambda(y)$。若 $I_s(\lambda)<\infty$，则 $U_s^\lambda$ 在 $\lambda$ 几乎处处有限。取 $M<\infty$ 使 $A=\{x:U_s^\lambda(x)\le M\}$ 有正 $\lambda$ 质量。对 $x\in A$，任意球 $B(x,r)$ 中的核至少为 $r^{-s}$，故

$$
\lambda(B(x,r))\le Mr^s.
\tag{40.4}
$$

在 $\lambda|_A$ 的支持之外选球心亦无妨：若球遇到 $A$，选交点并将半径加倍。用这些球覆盖 $A$ 得到正的 Hausdorff $s$ 维测度下界。因此 $\dim_H\operatorname{supp}\lambda\ge s$。应用到 $\nu_\theta$，得 $\dim_H\pi_\theta(K)\ge s$ 对几乎所有方向成立。

如果能找到一份非零测度满足统一球质量界 $\mu(B(x,r))\le Cr^d$（$0<r\le1$，$x\in K$），则每个 $0<s<d$ 都有有限 $s$ 能量。事实上，逐环 $2^{-j-1}<\lvert x-y\rvert\le2^{-j}$ 的贡献上界为 $2^{(j+1)s}C2^{-jd}$，构成收敛几何级数，距离大于一的部分也有限。选取可数的 $s$ 逐步逼近 $\min(1,d)$，取相应满方向测度集合的交。若已知 $\dim_H K=d$，再用投影为 Lipschitz 映射且目标是一维，便有

$$
\dim_H\pi_\theta(K)=\min(1,d)
\quad\text{对 }\eta\text{ 几乎处处 }\theta.
\tag{40.5}
$$

对一般的紧集 $K$，若使用经典 Frostman 引理（任意 $a<\dim_H K$ 存在支持于 $K$ 的非零有限正测度，满足半径 $r$ 的质量至多 $Cr^a$），可对可数的 $a$ 分别选测度，得到同样的式 (40.5)。本章已经证明从球质量界到投影维数的全部步骤；Frostman 引理本身不在本章证明范围。

## 40.3 在一维能量临界之上，用厚度平均得到密度

有限 $I_1(\mu)$ 时不能直接令 (40.3) 的 $s=1$。改用宽度 $2\delta$ 的窗口核

$$
k_\delta(t)=\frac{\mathbf1_{\lvert t\rvert<\delta}}{2\delta},
\qquad f_{\theta,\delta}=k_\delta*\nu_\theta
\qquad(\delta>0).
$$

两窗口相交长度恰为 $(2\delta-\lvert u\rvert)_+$，故

$$
\begin{aligned}
\int_{\mathbb R}f_{\theta,\delta}(t)^2dt
&=\iint \frac{(2\delta-\lvert\pi_\theta(x-y)\rvert)_+}{4\delta^2}\,d\mu(x)d\mu(y)\\
&\le\frac1{2\delta}\iint
\mathbf1_{\lvert\pi_\theta(x-y)\rvert<2\delta}\,d\mu(x)d\mu(y).
\end{aligned}
\tag{40.6}
$$

对 $\theta$ 求平均并用 (40.1)，每个非零 $v$ 给出的窗口上界至多为 $\min(1,2\delta/\lvert v\rvert)/(2\delta)\le \lvert v\rvert^{-1}$。原测度无原子，故略掉对角线，得到

$$
\int \|f_{\theta,\delta}\|_2^2\,d\eta(\theta)
\le I_1(\mu).
\tag{40.7}
$$

令 $\delta_j=2^{-j}$，Fatou 引理保证 $\int\liminf_j\|f_{\theta,\delta_j}\|_2^2d\eta\le I_1(\mu)$。几乎每个方向可取平方范数受界的子列；由 $L^2$ 中的弱序列紧性，进一步取弱收敛子列，记极限为 $f_\theta$。另一方面对每个紧支撑连续函数 $\varphi$，卷积交换积分给

$$
\int \varphi(t) f_{\theta,\delta}(t)\,dt
=\int(k_\delta*\varphi)(u)\,d\nu_\theta(u)
\longrightarrow\int\varphi\,d\nu_\theta
$$

（连续紧支撑函数一致连续，窗口平均一致趋向原函数）。弱 $L^2$ 极限对同一测试函数取积分为 $\int\varphi f_\theta\,dt$，且弱下半连续性给范数平方至多 $\liminf_j\|f_{\theta,\delta_j}\|_2^2$，故

$$
\boxed{
\nu_\theta=f_\theta\,dt,\qquad
\int \|f_\theta\|_2^2\,d\eta(\theta)\le I_1(\mu).
}
\tag{40.8}
$$

这里忽略零方向测度的异常集合。密度由推前唯一确定；其平方范数可由窗口卷积在 $L^2$ 中收敛的范数表达，因此是可测函数（也可用可数稠密测试函数取范数上确界）。若 $\mu$ 非零，$\pi_\theta(K)$ 有限长度且承载全部投影质量。Cauchy–Schwarz 给定量下界

$$
\mathcal L^1(\pi_\theta(K))\ge
\frac{\mu(K)^2}{\|f_\theta\|_2^2}>0.
\tag{40.9}
$$

有限一阶能量已足以推出长度为正，甚至平方可积密度；无需另外假定 $I_{1+\varepsilon}$ 有限。

## 40.4 例：四角 Cantor 集的所有方向并不一样

令 $C$ 为中三分 Cantor 集，$\sigma$ 为均匀 Cantor 概率，$\mu=\sigma\otimes\sigma$ 支撑于 $K=C\times C$。每个第 $n$ 级正方形边长 $3^{-n}$、质量 $4^{-n}$，沿每个坐标的半径 $r\le3^{-n}$ 区间最多碰到三个长度 $3^{-n}$ 的基本柱（端点无质量）。于是平面球最多碰到九个正方形。选 $3^{-n-1}<r\le3^{-n}$，可用 $9\cdot4^{-n}<36r^d$ 估计其质量，其中 $d=\log4/\log3>1$。同级四的幂次个方格给 Hausdorff 维数上界，质量分布原理给反向界，所以 $\dim_H K=d$。逐环求和知 $I_1(\mu)<\infty$。

轴向投影仅是 $\sigma$，没有 Lebesgue 密度。与轴成四十五度的投影为 $(X+Y)/\sqrt2$，从[上一章](39_cantor_convolution_full_support_and_singular_powers.md)知它支持一个完整区间但纯奇异。式 (40.8) 却说明除去角度零测集，其他方向均有 $L^2$ 密度。这并非矛盾：方向平均控制的是连续角分布上的几乎处处性质，不能排除个别几何共振。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 若 $v=(3,4)$，精确计算 $\eta\{\lvert\pi_\theta(v)\rvert\le 5/2\}$；核对 (40.1) 的线性上界。若把 $v$ 旋转九十度，概率会怎样改变？

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 利用 (40.2) 证明 $C_s\ge1$，且 $s\uparrow1$ 时 $C_s\to\infty$。若 $\lambda$ 经相似扩张 $x\mapsto a x$（$a\ne0$）推前，$I_s$ 怎样改变？

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 设 $\lambda$ 为概率测度且 $I_s(\lambda)=J<\infty$。证明 $A=\{U_s^\lambda\le2J\}$ 的质量至少为二分之一，并给出任何球覆盖 $A$ 的半径 $s$ 次幂之和的正下界。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 若 $\nu=\delta_0$，直接计算窗口卷积的平方范数；再取 $\nu=(\delta_0+\delta_a)/2$（$a>0$），计算范数关于 $a,\delta$ 的精确分段表达。为什么不能对原子测度承诺 (40.8) 的有限右边？

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 将 (40.9) 与 (40.8) 结合，证明概率测度且 $I_1(\mu)<\infty$ 时，对任意 $b>0$，长度小于 $b$ 的投影方向概率至多 $\min(1,bI_1(\mu))$。这是否保证每一个方向都有正长度？

</div>
