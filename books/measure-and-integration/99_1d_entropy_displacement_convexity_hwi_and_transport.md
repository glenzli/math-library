# 第九十九章 一维运输中的熵位移凸性、HWI 与运输信息不等式

第82章已经证明一维 Wasserstein-2 几何就是分位函数在 $L^2(0,1)$ 中的凸几何。这里把概率密度的相对熵放入这个坐标系：原来含有密度对数的积分会变成分位函数导数的负对数积分，于是位移凸性、运输距离及 Fisher 信息之间的关系可以由普通凸函数的不等式和分部积分直接推出。为了把分析重点放在几何机制上，本章先在固定紧区间上处理严格正的光滑密度。

## 99.1 从密度熵到分位能量

固定 $a<b$、$V\in C^2([a,b])$，设
$$
\gamma(dx)=Z^{-1}e^{-V(x)}\,dx,\qquad Z=\int_a^b e^{-V(x)}\,dx .
$$
考虑概率 $\mu(dx)=\rho(x)dx$，其中 $\rho\in C^1([a,b])$ 且处处严格正。定义相对熵和相对 Fisher 信息
$$
H(\mu\mid\gamma)=\int_a^b\rho\log\frac{\rho}{Z^{-1}e^{-V}}\,dx,
\qquad
I(\mu\mid\gamma)=\int_a^b\rho|(\log\rho+V)'|^2\,dx .
$$
两者在此类密度上有限。将 $h=\rho/(Z^{-1}e^{-V})$ 代入，利用 $h\log h-h+1\ge0$ 和 $\int h\,d\gamma=1$，知 $H\ge0$，等号当且仅当 $h\equiv1$（严格正的连续密度使几乎处处相等变为处处相等）。

记 $Q$ 为 $\mu$ 的分位函数。在此假设下，累计分布函数严格递增，$Q\in C^2([0,1])$，$Q(0)=a,Q(1)=b$，且 $\rho(Q(u))Q'(u)=1$。所以换元 $x=Q(u)$ 得
$$
\mathcal H(Q):=H(\mu\mid\gamma)
=\int_0^1[-\log Q'(u)+V(Q(u))]\,du+\log Z .
$$
反过来，任何满足上述端点、严格正导数的 $C^2$ 函数都给出这种密度。集合在凸组合下保持端点与严格正导数，因而构成 $L^2(0,1)$ 中的一个凸子集（不声称在 $L^2$ 中闭）。

## 99.2 位移强凸性

假设 $V''(x)\ge\kappa$，$\kappa$ 可以为任意实数。令 $\mu_0,\mu_1$ 的分位函数分别为 $Q_0,Q_1$，$\Delta Q=Q_1-Q_0$，并设
$$
Q_t=(1-t)Q_0+tQ_1,\quad 0\le t\le1.
$$
由第82章，这正是 $W_2$ 常速测地线的分位函数，$\|\Delta Q\|_2=W_2(\mu_0,\mu_1)$。由于导数有统一正下界，可逐次对 $\mathcal H(Q_t)$ 微分：
$$
\frac{d^2}{dt^2}\mathcal H(Q_t)
=\int_0^1\left[\frac{(\Delta Q')^2}{(Q_t')^2}+V''(Q_t)(\Delta Q)^2\right]du
\ge\kappa\|\Delta Q\|_2^2.
$$
记右侧常数为 $K$；函数 $\mathcal H(Q_t)-Kt^2/2$ 凸，利用两端点的凸性界并整理，得
$$
\mathcal H(Q_t)\le(1-t)\mathcal H(Q_0)+t\mathcal H(Q_1)
-\frac{\kappa}{2}t(1-t)W_2^2(\mu_0,\mu_1).
$$
对同一函数使用原点切线下界，得到另一个重要形式
$$
\mathcal H(Q_1)\ge\mathcal H(Q_0)
+\left.\frac d{dt}\mathcal H(Q_t)\right|_{t=0}
+\frac\kappa2\|\Delta Q\|_2^2 .
$$
若 $\kappa=0$，负对数项的严格凸性甚至给出不同分位函数之间的严格凸性：若 $\Delta Q\not\equiv0$，它的导数不可能恒零，否则由两端点为零得到 $\Delta Q=0$；连续性使导数平方在一段正测度区间上严格正。

## 99.3 一阶变化与 Fisher 信息

向量变分 $v=Q_1-Q_0$ 满足 $v(0)=v(1)=0$，从积分公式得到
$$
D\mathcal H(Q)[v]=\int_0^1\left[-\frac{v'}{Q'}+V'(Q)v\right]du
=\int_0^1G_Qv\,du
$$
其中
$$
G_Q=V'(Q)-\frac{Q''}{(Q')^2}.
$$
分部积分的边界项 $[-v/Q']_0^1$ 为零，这也是采用共同固定区间的重要原因。再由 $\log\rho(Q)=-\log Q'$ 对 $u$ 微分，并除以 $Q'$，得
$$
G_Q(u)=(\log\rho+V)'(Q(u)),\qquad
\|G_Q\|_{L^2(0,1)}^2=I(\mu\mid\gamma).
$$
这使 Fisher 信息成为能量一阶梯度在分位 $L^2$ 空间的平方范数。将位移凸性写为一阶不等式：
$$
\mathcal H(R)\ge\mathcal H(Q)+\langle G_Q,R-Q\rangle
+\frac\kappa2\|R-Q\|_2^2
$$
对这里所有合法分位函数 $Q,R$ 成立。交换 $Q,R$ 并相加，还得到单调性
$$
\langle G_Q-G_R,Q-R\rangle\ge\kappa\|Q-R\|_2^2.
$$

## 99.4 HWI、运输-熵与对数 Sobolev

**定理。** 对上述光滑严格正密度，若 $V''\ge\kappa$，则
$$
H(\mu\mid\gamma)\le W_2(\mu,\gamma)\sqrt{I(\mu\mid\gamma)}
-\frac\kappa2 W_2^2(\mu,\gamma).
$$
若进一步 $\kappa>0$，则
$$
W_2^2(\mu,\gamma)\le \frac2\kappa H(\mu\mid\gamma),\qquad
H(\mu\mid\gamma)\le\frac1{2\kappa}I(\mu\mid\gamma).
$$

证明：令参考概率分位函数为 $Q_\gamma$，$H(\gamma\mid\gamma)=0$。将 $R=Q_\gamma$ 代入一阶强凸不等式，整理并由 Cauchy–Schwarz，
$$
\mathcal H(Q)\le\langle G_Q,Q-Q_\gamma\rangle-\frac\kappa2\|Q-Q_\gamma\|_2^2
\le\sqrt{I}\,W_2-\frac\kappa2 W_2^2.
$$
这是以熵（H）、运输距离（W）、信息（I）命名的 HWI 不等式。由于 $\log\rho_\gamma+V=-\log Z$ 为常数，$G_{Q_\gamma}=0$，故以 $Q_\gamma$ 为展开基点，直接得到 $\mathcal H(Q)\ge\kappa\|Q-Q_\gamma\|_2^2/2$。最后，若 $\kappa>0$，将 HWI 右端配方：
$$
W\sqrt I-\frac\kappa2W^2
=\frac{I}{2\kappa}-\frac\kappa2(W-\sqrt I/\kappa)^2\le\frac{I}{2\kappa}.
$$
证毕。这里不使用任何对数 Sobolev 或运输不等式作为证明输入。

最后一种公式可以改写成常见的函数形式。若 $h$ 为严格正的 $C^1$ 函数，$\int h^2d\gamma=1$，则取 $\rho=h^2\rho_\gamma$，有
$$
I(\mu\mid\gamma)=4\int_a^b |h'|^2\,d\gamma,\qquad
\int h^2\log h^2\,d\gamma\le\frac2\kappa\int|h'|^2\,d\gamma .
$$
以严格正的光滑近似（对实 $C^1$ 函数 $h$，用 $(h^2+\epsilon^2)^{1/2}$ 并归一化）和支配收敛也可得到一般实 $C^1$ 函数形式。对更广的密度类、无界区域或高维的推广，还需要单独建立逼近与紧性论证；本章只使用已经明确的紧区间假设。

## 习题

<div data-mb-exercise="ch99-ex01">

由分位函数严格求得 $\mathcal H(Q)$，并证明相对熵非负及取等条件。

</div>
<div data-mb-exercise="ch99-ex02">

计算位移插值的二阶导数，推出两端点强凸不等式与一阶切线不等式；说明 $V''\ge0$ 时的严格凸性。

</div>
<div data-mb-exercise="ch99-ex03">

证明 $G_Q$ 的变分公式、边界项消失及其平方范数等于 Fisher 信息。由一阶不等式导出梯度强单调性。

</div>
<div data-mb-exercise="ch99-ex04">

从一阶强凸性证明 HWI、运输-熵和对数 Sobolev 三个不等式，并解释最后两个为什么在 $\kappa=0$ 时不能由本证明得到有限系数。

</div>
<div data-mb-exercise="ch99-ex05">

将对数 Sobolev 式改写成 $\int h^2d\gamma=1$ 时的函数形式，并通过正值近似推广到不恒正的实 $C^1$ 函数。

</div>

[本章习题解答](SOLUTIONS.md#第九十九章)
