# 第九十九章　一维最优运输中的相对熵位移凸性与 HWI 不等式

第82章给出一维 Wasserstein-2 空间与分位数函数的 $L^2(0,1)$ 凸集之间的等距表示。本章在共同的固定紧区间上考察严格正的光滑概率密度，将相对熵表示为分位数函数的能量泛函。利用负对数函数的凸性和分部积分，证明位移凸性、HWI 不等式及运输-熵和对数 Sobolev 不等式。

## 99.1 相对熵的分位数能量表示

固定 $a<b$、$V\in C^2([a,b])$，设
$$
\gamma(dx)=Z^{-1}e^{-V(x)}\,dx,\qquad Z=\int_a^b e^{-V(x)}\,dx .
$$
考虑概率测度 $\mu(dx)=\rho(x)dx$，其中 $\rho\in C^1([a,b])$ 且处处严格正。定义相对熵和相对 Fisher 信息
$$
H(\mu\mid\gamma)=\int_a^b\rho\log\frac{\rho}{Z^{-1}e^{-V}}\,dx,
\qquad
I(\mu\mid\gamma)=\int_a^b\rho|(\log\rho+V)'|^2\,dx .
$$
两个泛函在此类密度上均有限。将 $h=\rho/(Z^{-1}e^{-V})$ 代入，利用 $h\log h-h+1\ge0$ 和 $\int h\,d\gamma=1$，可得 $H\ge0$，等号当且仅当 $h\equiv1$（严格正的连续密度使几乎处处相等变为处处相等）。

记 $Q$ 为 $\mu$ 的分位数函数。在此假设下，分布函数是由 $[a,b]$ 到 $[0,1]$ 的严格递增 $C^2$ 双射，且导数有正下界，$Q\in C^2([0,1])$，$Q(0)=a,Q(1)=b$，且 $\rho(Q(u))Q'(u)=1$。应用变量代换 $x=Q(u)$ 得
$$
\mathcal H(Q):=H(\mu\mid\gamma)
=\int_0^1[-\log Q'(u)+V(Q(u))]\,du+\log Z .
$$
反之，任何满足上述端点、严格正导数的 $C^2$ 函数，其逆函数在 $[a,b]$ 上严格递增，导数给出一个积分为一且具有上述性质的概率密度。这些函数的凸组合保持端点与严格正导数，因而构成 $L^2(0,1)$ 中的一个凸子集（不声称在 $L^2$ 中闭）。

## 99.2 相对熵的位移凸性

假设 $V''(x)\ge\kappa$，$\kappa$ 取任意实数值。令 $\mu_0,\mu_1$ 的分位数函数分别为 $Q_0,Q_1$，$\Delta Q=Q_1-Q_0$，并设
$$
Q_t=(1-t)Q_0+tQ_1,\quad 0\le t\le1.
$$
由第82章，该插值是 $W_2$ 常速测地线的分位数函数，$\|\Delta Q\|_2=W_2(\mu_0,\mu_1)$。由于两端分位数函数的导数均具有正下界，插值的导数也具有统一正下界；在紧参数域内，被积函数的前两阶时间导数均连续有界，故可在积分号下对 $\mathcal H(Q_t)$ 微分：
$$
\frac{d^2}{dt^2}\mathcal H(Q_t)
=\int_0^1\left[\frac{(\Delta Q')^2}{(Q_t')^2}+V''(Q_t)(\Delta Q)^2\right]du
\ge\kappa\|\Delta Q\|_2^2.
$$
记右侧常数为 $K$；函数 $\mathcal H(Q_t)-Kt^2/2$ 凸，应用凸函数在两端点连线下方的性质，整理可得
$$
\mathcal H(Q_t)\le(1-t)\mathcal H(Q_0)+t\mathcal H(Q_1)
-\frac{\kappa}{2}t(1-t)W_2^2(\mu_0,\mu_1).
$$
对同一函数应用初始点处的切线下界，得到一阶支撑不等式
$$
\mathcal H(Q_1)\ge\mathcal H(Q_0)
+\left.\frac d{dt}\mathcal H(Q_t)\right|_{t=0}
+\frac\kappa2\|\Delta Q\|_2^2 .
$$
若 $\kappa=0$，负对数项的严格凸性使不同分位数函数之间的能量仍严格凸：若 $\Delta Q\not\equiv0$，其导数不可能恒零，否则由两端点为零得到 $\Delta Q=0$；连续性使导数平方在一个正测度区间上为正。

## 99.3 一阶变分及 Fisher 信息

沿从 $Q=Q_0$ 到 $Q_1$ 的线性插值计算，变分方向 $v=Q_1-Q_0$ 满足 $v(0)=v(1)=0$，由能量积分表示可得
$$
D\mathcal H(Q)[v]=\int_0^1\left[-\frac{v'}{Q'}+V'(Q)v\right]du
=\int_0^1G_Qv\,du
$$
其中
$$
G_Q=V'(Q)-\frac{Q''}{(Q')^2}.
$$
分部积分的边界项 $[-v/Q']_0^1$ 为零，这是共同固定支撑区间的端点条件所保证的。再由 $\log\rho(Q)=-\log Q'$ 关于 $u$ 微分，并除以 $Q'$，得
$$
G_Q(u)=(\log\rho+V)'(Q(u)),\qquad
\|G_Q\|_{L^2(0,1)}^2=I(\mu\mid\gamma).
$$
因此 Fisher 信息等于一阶变分代表 $G_Q$ 在分位 $L^2$ 空间的平方范数。这里的微分只沿保持端点与正导数的容许光滑路径计算；这不意味着含有 $Q'$ 的能量可在任意 $L^2$ 邻域中作 Fréchet 微分。由位移凸性得到一阶不等式：
$$
\mathcal H(R)\ge\mathcal H(Q)+\langle G_Q,R-Q\rangle
+\frac\kappa2\|R-Q\|_2^2
$$
对上述容许分位数函数 $Q,R$ 成立。交换 $Q,R$ 并相加，可得如下单调性不等式
$$
\langle G_Q-G_R,Q-R\rangle\ge\kappa\|Q-R\|_2^2.
$$

## 99.4 HWI、运输-熵与对数 Sobolev 不等式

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

**证明。** 令参考概率测度的分位数函数为 $Q_\gamma$，$H(\gamma\mid\gamma)=0$。将 $R=Q_\gamma$ 代入一阶支撑不等式（对任意实数 $\kappa$ 成立），移项后应用 Cauchy–Schwarz 不等式可得
$$
\mathcal H(Q)\le\langle G_Q,Q-Q_\gamma\rangle-\frac\kappa2\|Q-Q_\gamma\|_2^2
\le\sqrt{I}\,W_2-\frac\kappa2 W_2^2.
$$
第一式即为 HWI 不等式，其中 H、W、I 分别代表相对熵、运输距离和 Fisher 信息。由于 $\log\rho_\gamma+V=-\log Z$ 为常数，$G_{Q_\gamma}=0$，故在 $Q_\gamma$ 处应用一阶支撑不等式，直接得到 $\mathcal H(Q)\ge\kappa\|Q-Q_\gamma\|_2^2/2$。最后，若 $\kappa>0$，将 HWI 右端配方：
$$
W\sqrt I-\frac\kappa2W^2
=\frac{I}{2\kappa}-\frac\kappa2(W-\sqrt I/\kappa)^2\le\frac{I}{2\kappa}.
$$
证毕。证明仅使用相对熵的位移凸性与一阶变分公式，未预先假定运输不等式或对数 Sobolev 不等式。

以下仍假设 $\kappa>0$；对数 Sobolev 不等式可以改写为函数不等式。若 $h$ 为严格正的 $C^1$ 函数，$\int h^2d\gamma=1$，则取 $\rho=h^2\rho_\gamma$，有
$$
I(\mu\mid\gamma)=4\int_a^b |h'|^2\,d\gamma,\qquad
\int h^2\log h^2\,d\gamma\le\frac2\kappa\int|h'|^2\,d\gamma .
$$
对任意实 $C^1$ 函数 $h$ 并仍要求 $\int h^2d\gamma=1$，令 $h_\epsilon=(h^2+\epsilon^2)^{1/2}/(1+\epsilon^2)^{1/2}$。所得函数严格正且平方积分归一化；$h_\epsilon^2\to h^2$ 一致，由此得到熵积分收敛（在零处令 $0\log0=0$）。又 $|h_\epsilon'|^2=h^2|h'|^2/[(h^2+\epsilon^2)(1+\epsilon^2)]\le|h'|^2$，故取极限得到同一不等式。对更广的密度类、无界区域或高维的推广，仍需另外证明相应的逼近与紧性性质，本章的结论限于上述紧区间密度条件。

## 99.5 习题

<div data-mb-exercise="ch99-ex01">

由分位数函数的变量代换推出 $\mathcal H(Q)$，并证明相对熵非负及取等条件。

</div>
<div data-mb-exercise="ch99-ex02">

计算位移插值的二阶导数，推出带曲率下界 $\kappa$ 的位移凸性不等式与一阶支撑不等式；说明 $V''\ge0$ 时的严格凸性。

</div>
<div data-mb-exercise="ch99-ex03">

证明 $G_Q$ 的变分公式、边界项消失及其平方范数等于 Fisher 信息。由一阶不等式导出一阶变分代表的单调性不等式。

</div>
<div data-mb-exercise="ch99-ex04">

从一阶支撑不等式证明 HWI，并在 $\kappa>0$ 时证明运输-熵和对数 Sobolev 不等式，并解释最后两个为什么在 $\kappa=0$ 时不能由本证明得到有限系数。

</div>
<div data-mb-exercise="ch99-ex05">

在 $\kappa>0$ 时，将对数 Sobolev 式改写成 $\int h^2d\gamma=1$ 时的函数形式，并通过正值近似推广到不要求严格为正的实 $C^1$ 函数。

</div>

[本章习题解答](SOLUTIONS.md#第九十九章)
