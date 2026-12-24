# 第三十八章　Legendre 多项式的 Laplace 积分与内部渐近

生成函数能一次给出所有 Legendre 多项式，但从它直接读出高次曲线的振荡，往往不如换一种表示。Laplace 积分把整条振荡曲线写作一族复数的高次幂平均。只要观察点不靠近区间端点，绝大部分的幂会衰减，积分只需要看两个小角度邻域。两个邻域的贡献具有相反相位，合起来才是实值余弦；振幅、相位偏移和余项阶也都能从这一步中算出来。

## 38.1 从生成函数到复数幂平均

对 $0\le\theta\le\pi$，令 $w_\theta(u)=\cos\theta+i\sin\theta\cos u$。有

$$
P_n(\cos\theta)=\frac1\pi\int_0^\pi w_\theta(u)^n\,du.
$$

验证时将右边乘 $z^n$ 并对 $n$ 求和。因 $|w_\theta|\le1$，在充分小的 $|z|$ 上可交换积分与求和，得到 $(1-z\cos\theta-iz\sin\theta\cos u)^{-1}$ 的积分。设 $A=1-z\cos\theta,\ B=iz\sin\theta$。按 $B\cos u/A$ 展开；奇次余弦平均为零，偶次平均为 $\binom{2k}{k}/4^k$。因此积分化为 $(A^2-B^2)^{-1/2}=(1-2z\cos\theta+z^2)^{-1/2}$，平方根选 $z=0$ 时为一的分支。这是 [第六章](06_legendre_equation_and_generating_function.md) 的生成函数，逐项比较即得公式。

这个表示立即给出 $|P_n|\le1$（$x\in[-1,1]$）。当 $n\ge1$ 且 $x$ 在开区间内时，除积分变量的两个端点外都有 $|w_\theta|<1$，所以不等式严格。这里积分变量的端点与多项式定义域的端点不是一回事：内部渐近正是由积分变量的这两个端点产生。

## 38.2 两个复高斯邻域

固定 $\delta\in(0,\pi/2)$，只考虑 $\delta\le\theta\le\pi-\delta$。因为

$$
|w_\theta(u)|^2=1-\sin^2\theta\,\sin^2 u,
$$

离 $u=0,\pi$ 有固定距离的部分，其积分按几何速度趋零。在 $u=0$ 附近，

$$
e^{-i\theta}w_\theta(u)=1-\kappa_\theta u^2+O_\delta(u^4),\qquad
\kappa_\theta=\tfrac12 i\sin\theta\,e^{-i\theta}
              =\tfrac12\sin\theta\,e^{i(\pi/2-\theta)} .
$$

其对数为 $-\kappa_\theta u^2+R_\theta(u)$，其中 $|R_\theta(u)|\le C_\delta u^4$。系数满足 $\operatorname{Re}\kappa_\theta\ge\sin^2\delta/2>0$。把邻域半径取得足够小，便使指数插值 $-\kappa_\theta u^2+v R_\theta(u)$ 的实部对 $0\le v\le1$ 都不超过 $-c_\delta u^2$。用指数差的积分公式，替换成高斯造成的积分误差至多为

$$
C_\delta n\int_0^\infty u^4 e^{-c_\delta n u^2}\,du
=O_\delta(n^{-3/2}).
$$

高斯延伸到整个半轴只增加指数小的尾。半轴复高斯积分为 $\sqrt\pi/(2\sqrt{n\kappa_\theta})$，可先在正实参数上计算，再解析延拓到右半平面。$u=\pi$ 端点的积分与 $u=0$ 的复共轭，因为 $w_\theta(\pi-u)=\overline{w_\theta(u)}$。

## 38.3 读出振幅和相位

把两端贡献相加并除以 $\pi$，得到内部渐近

$$
P_n(\cos\theta)=
\sqrt{\frac{2}{\pi n\sin\theta}}\,
\cos\!\left((n+\tfrac12)\theta-\tfrac{\pi}{4}\right)
+O_\delta(n^{-3/2}),
\qquad \delta\le\theta\le\pi-\delta .
$$

相位里多出的 $\theta/2-\pi/4$ 来自复平方根 $\kappa_\theta^{-1/2}$，并不是把实高斯的结果乘上振幅就能补回来。在 $\theta=\pi/2$，余弦变成 $\cos(n\pi/2)$，反映了奇数次多项式在零点为零。这个式子的误差常数依赖 $\delta$；若 $\theta$ 与 $1/n$ 同阶，两个角度邻域不再由同一固定 Gaussian 估计控制，下一章会换成 Bessel 极限。

## 38.4 习题

<div data-mb-exercise="ch38-ex01">

**1. 偶次余弦矩与低次检验。** 用分部积分求 $\pi^{-1}\int_0^\pi\cos^{2k}u\,du$，再用 Laplace 表示直接求 $P_0(x),P_1(x),P_2(x)$。

</div>

<div data-mb-exercise="ch38-ex02">

**2. 端点才会达到一。** 用积分证明 $P_n(-x)=(-1)^nP_n(x)$；另证明当 $n\ge1$ 时，$[-1,1]$ 上 $|P_n(x)|=1$ 只在两端成立。

</div>

<div data-mb-exercise="ch38-ex03">

**3. 算出特定位置的相位。** 对 $x=1/2$，给出内部渐近的显式振幅与相位。如果只保留 $\cos(n\pi/3)$，误差一般还会是 $O(n^{-3/2})$ 吗？

</div>

<div data-mb-exercise="ch38-ex04">

**4. 正中央的精确值。** 由生成函数求 $P_{2m}(0)$ 与 $P_{2m+1}(0)$，再用 Stirling 公式核对内部渐近的振幅和符号。

</div>

<div data-mb-exercise="ch38-ex05">

**5. 余项如何圈出零点。** 设 $\theta_{n,k}=(k+3/4)\pi/(n+1/2)$，并限制这些角落在固定闭子区间 $J\subset(0,\pi)$。证明对充分大的 $n$，在每个 $\theta_{n,k}$ 的 $O_J(n^{-2})$ 邻域内至少有一个 $P_n(\cos\theta)$ 的零点。

</div>

[本章习题解答](SOLUTIONS.md#第三十八章)
