# 第一百零一章　相对熵的变分表示、下半连续性及位移凸性推广

本章将相对熵扩展为紧区间概率测度空间上的取扩展实数值泛函。先建立相对熵的变分表示并证明弱下半连续性，再构造有限熵测度的严格正光滑密度恢复序列，从而将第99章的位移凸性与运输-熵不等式推广至整个紧区间概率测度空间。

## 101.1 扩展值相对熵

令 $I=[a,b]$、$a<b$，$V\in C^2(I)$，参考概率测度 $\gamma=r(x)dx$，$r=Z^{-1}e^{-V}$，$Z=\int_I e^{-V}dx$。由于区间紧，$r$ 具有严格正下界和有限上界。对任意 Borel 概率测度 $\mu$ 定义
$$
H(\mu\mid\gamma)=
\begin{cases}
\int h\log h\,d\gamma,&\mu\ll\gamma,\ h=d\mu/d\gamma,\\
+\infty,&\mu\not\ll\gamma.
\end{cases}
$$
约定 $0\log0=0$。因为 $x\log x\ge-1/e$，其负部在概率空间上积分有限，故该泛函取值于 $\mathbb R\cup\{+\infty\}$，不涉及未定义的无穷减无穷。由 $x\log x-x+1\ge0$ 且 $\int h\,d\gamma=1$，熵非负，当且仅当 $\mu=\gamma$ 时取零。对 $\mu=\rho dx$ 同样有
$$
H(\mu\mid\gamma)=\int_I \rho\log\rho\,dx+\int_I V\,d\mu+\log Z .
$$
势能项有限，且 $s\log s$ 的负部在有限长度区间上可积，因此相对熵有限等价于 $\int \rho\log\rho$ 有限。这里不要求 $\rho$ 连续、严格正或者有界。

## 101.2 相对熵的变分表示

**定理。** 在上述概率空间上，
$$
\boxed{
H(\mu\mid\gamma)=\sup_{\phi\in C(I;\mathbb R)}
\left[\int_I\phi\,d\mu-\log\int_I e^\phi\,d\gamma\right].
}
$$
**证明。** 先考察有界 Borel 测试函数。若 $\mu\ll\gamma$，设 $\gamma_\phi=e^\phi\gamma/\int e^\phi d\gamma$，它和 $\gamma$ 等价，且
$$
H(\mu\mid\gamma_\phi)
=H(\mu\mid\gamma)-\int\phi\,d\mu+\log\int e^\phi d\gamma\ge0.
$$
该恒等式由密度比代入熵的定义得到，增加的各项均有限，熵无穷时仍有意义。故各测试函数的变分值不超过熵；若 $\mu\not\ll\gamma$，此上界显然。

当 $\mu\ll\gamma$，令 $\phi_n=\max(-n,\min(n,\log h))$，$h=0$ 上取 $-n$。则 $e^{\phi_n}\to h$，且 $0\le e^{\phi_n}\le h+1$，故 $\int e^{\phi_n}d\gamma\to1$。$\int\phi_n\,d\mu=\int h\phi_n\,d\gamma$，在 $h\ge1$ 部分被积函数非负，且单调趋于 $h\log h$；在 $0<h<1$ 部分绝对值由 $-h\log h\le1/e$ 支配而收敛。因此相应变分值趋于 $H(\mu\mid\gamma)$（包括 $+\infty$）。若 $\mu\not\ll\gamma$，存在 Borel 集 $A$ 使 $\gamma(A)=0,\mu(A)>0$，取 $\phi_n=n1_A$，其测试值为 $n\mu(A)$，趋于无穷。故有界 Borel 测试的上确界就是熵。

下面证明连续测试函数足以达到同一上确界：对给定有界 $\phi$，在有限 Radon 测度 $\mu+\gamma$ 下可选取一致有界的连续函数在 $L^1$ 逼近它。具体而言，先用有界简单函数一致逼近；对每个 Borel 集，由内外正则性选取紧子集与开超集，使二者差集的 $\mu+\gamma$ 质量小，再用 Urysohn 引理构造取值于 $[0,1]$ 的连续函数在该紧集上为一、在开集补集上为零，得到示性函数的 $L^1$ 逼近；线性组合后必要时将结果截断到原来的值域界。于是 $\int\phi_j\,d\mu\to\int\phi\,d\mu$，并因指数在共同有界区间 Lipschitz，$\int e^{\phi_j}d\gamma\to\int e^\phi d\gamma>0$，其对数也收敛。所以任一个 Borel 测试值可被连续测试函数的变分值逼近。证毕。

上述变分定理也适用于任意紧致度量空间 $X$ 上的 Borel 概率测度 $\mu,\gamma$，只须将 $I$ 换成 $X$。相对熵仍用第101.1节的 Radon–Nikodym 定义；非负性、截断对数与奇异部分的测试都仅使用测度为概率这一性质，而连续逼近只用有限 Borel 测度 $\mu+\gamma$ 在紧致度量空间上的 Radon 正则性。特别不要求参考概率有关于 Lebesgue 测度的密度。此推广将在运输熵的对偶表示中使用。

## 101.3 概率弱收敛下的下半连续性

若 $\mu_n\Rightarrow\mu$（在紧区间上概率测度的弱收敛），则对每个固定 $\phi\in C(I)$，
$$
\int\phi\,d\mu_n-\log\int e^\phi d\gamma\longrightarrow
\int\phi\,d\mu-\log\int e^\phi d\gamma.
$$
因为每个左侧值均不超过 $H(\mu_n\mid\gamma)$，先取下极限，再对 $\phi$ 取上确界，可得
$$
H(\mu\mid\gamma)\le\liminf_{n\to\infty}H(\mu_n\mid\gamma).
$$
在本章的紧区间参考测度条件下，特别地，对有原子的概率极限，其熵为无穷，因此任何弱收敛到它的概率列的熵都趋于 $+\infty$（扩展实数意义，包括某些项已经为无穷的情形）。例如用宽度 $\epsilon$ 的均匀密度逼近点质量，相对熵的主项为 $\log(1/\epsilon)$。在有界区间内，弱收敛与 $W_2$ 收敛等价（第79、80章的矩收敛判据，紧支撑使距离矩尾积分一致趋于零），故熵也是 $W_2$ 下半连续的。

## 101.4 有限相对熵测度的光滑恢复序列

**引理。** 若 $\mu=\rho dx$、$H(\mu\mid\gamma)<\infty$，存在严格正 $C^\infty(I)$ 概率密度 $\rho_n$，使 $\|\rho_n-\rho\|_{L^1}\to0$ 且 $H(\rho_n dx\mid\gamma)\to H(\mu\mid\gamma)$。

**证明。** 先对区间划分为 $2^n$ 个等长子段（相邻段的共有端点按半开区间分配，不影响 Lebesgue 积分），令 $\widetilde\rho_n$ 为在各段取 $\rho$ 的平均值的非负阶梯函数。所得密度积分均为一，且 $\widetilde\rho_n\to\rho$ 于 $L^1$：分段平均算子是 $L^1$ 收缩，对连续函数由一致连续性知分段平均一致收敛；再用连续函数的 $L^1$ 稠密性得到一般结论。由 Jensen（$s\log s$ 凸），
$$
\int \widetilde\rho_n\log\widetilde\rho_n\le\int\rho\log\rho.
$$
势能项 $\int V\widetilde\rho_n\to\int V\rho$ 由 $V$ 有界而成立。上式与势能收敛给出相对熵的上极限不超过原值；应用第101.3节的下半连续性得到反向下极限估计，故阶梯密度所对应概率测度的相对熵收敛。

现在固定 $n$，把有限阶梯函数 $\widetilde\rho_n$ 延拓到实直线，在区间外分别取首、末子区间的常值，然后与积分为一、非负且支撑在 $[-\epsilon,\epsilon]$ 的光滑近似恒等核卷积，所得为光滑非负且一致有界的函数；在不同于有限个跳跃点的位置，当卷积半径足够小时所得函数等于原常值，因此在 $I$ 上几乎处处收敛且由支配收敛得到 $L^1$ 收敛。所得函数在区间上的积分趋于一，加上正常数 $\epsilon$ 后再除以总质量，得到光滑严格正密度 $\rho_{n,\epsilon}$，对固定 $n$ 同样逐点几乎处处收敛且有统一有限上界。连续函数 $s\log s$ 在此有界值域上有界（包括零），所以熵也收敛。这一步不需要对全部 $n$ 一致的密度上界，固定每个 $n$ 的密度上界即足够。选择 $\epsilon_n$ 足够小，使与阶梯概率的 $L^1$ 差及熵差均不超过 $1/n$，得到所需恢复序列。证毕。

## 101.5 位移凸性与运输-熵不等式的推广

设 $V''\ge\kappa$，取任意具有有限相对熵的概率 $\mu_0,\mu_1$，分位数函数 $Q_0,Q_1$，$Q_\lambda=(1-\lambda)Q_0+\lambda Q_1$ 对应 Wasserstein 测地线（第82章）。对两个端点测度分别使用上述恢复序列。$L^1$ 收敛推出概率弱收敛，在紧区间上等价于 $W_2$ 收敛；由分位等距公式，$Q_{i,n}\to Q_i$ 于 $L^2$。因此 $Q_{\lambda,n}\to Q_\lambda$ 于 $L^2$，且端点距离也收敛。对严格正光滑密度使用第99章的位移凸性，
$$
H(\mu_{\lambda,n}\mid\gamma)\le
(1-\lambda)H(\mu_{0,n}\mid\gamma)+\lambda H(\mu_{1,n}\mid\gamma)
-\frac\kappa2\lambda(1-\lambda)W_2^2(\mu_{0,n},\mu_{1,n}).
$$
令 $n\to\infty$，由下半连续性，左端的下极限不小于极限测度的熵，右端收敛，故
$$
\boxed{H(\mu_\lambda\mid\gamma)\le(1-\lambda)H(\mu_0\mid\gamma)+\lambda H(\mu_1\mid\gamma)-\frac\kappa2\lambda(1-\lambda)W_2^2(\mu_0,\mu_1).}
$$
若至少一个端点的熵为无穷，则严格内点参数 $0<\lambda<1$ 时右侧为无穷，不等式自动成立；端点参数直接按恒等式处理，避免使用 $0\cdot\infty$。所以扩展值熵在全部分位数函数构成的闭凸集上是 $\kappa$ 凸函数，即 $Q\mapsto H(Q_\#\mathcal L^1|_{(0,1)}\mid\gamma)-\tfrac\kappa2\|Q\|_2^2$ 为凸函数；当 $\kappa>0$ 时是通常的强凸性。

当 $\kappa>0$，第99章的运输-熵不等式也可推广：若 $\mu$ 有限熵，对恢复序列应用该不等式并取极限，得到
$$
W_2^2(\mu,\gamma)\le\frac2\kappa H(\mu\mid\gamma).
$$
若熵无穷，右侧无穷亦成立。需要导数的 Fisher 信息不等式并不能仅靠熵恢复序列自动推广，因为上述恢复序列未同时控制 Fisher 信息。因此本节的推广限于所证的位移凸性与运输-熵不等式。

## 101.6 习题

<div data-mb-exercise="ch101-ex01">

证明扩展相对熵非负且当且仅当概率测度等于参考概率测度时取零，并证明有界 Borel 测试的对数指数变分上界。

</div>
<div data-mb-exercise="ch101-ex02">

用截断对数密度与参考测度的零测集上的测试函数分别证明变分公式的反向不等式，说明如何从 Borel 测试逼近到连续测试。

</div>
<div data-mb-exercise="ch101-ex03">

证明熵在概率测度弱收敛下的下半连续性，并对区间内宽度 $\epsilon$ 的均匀密度逼近某个点，求相对熵的发散主项。

</div>
<div data-mb-exercise="ch101-ex04">

构造有限熵密度的阶梯密度恢复序列及严格正光滑密度恢复序列，证明 $L^1$ 和熵同时收敛。

</div>
<div data-mb-exercise="ch101-ex05">

借助分位数函数 $L^2$ 逼近与下半连续性推广位移凸性及运输-熵界，说明为什么不能自动得到 Fisher 信息收敛的恢复序列。

</div>

[本章习题解答](SOLUTIONS.md#第一百零一章)
