# 第一百零一章 相对熵的变分表示、弱下半连续与位移凸性推广

第99、100章在严格正光滑密度的条件下建立了相对熵的位移凸性、运输信息不等式和分位梯度流。为了定义对一般概率可用的时离散梯度流，我们不能把密度光滑性当作隐含条件。本章以熵的变分公式证明它在概率测度弱拓扑下的下半连续性，再构造有限熵概率的光滑正密度恢复列，把位移凸性及运输-熵下界严格推广到整个紧区间概率空间。

## 101.1 扩展相对熵

令 $I=[a,b]$、$a<b$，$V\in C^2(I)$，参考概率 $\gamma=r(x)dx$，$r=Z^{-1}e^{-V}$，$Z=\int_I e^{-V}dx$。由于区间紧，$r$ 具有严格正下界和有限上界。对任意 Borel 概率 $\mu$ 定义
$$
H(\mu\mid\gamma)=
\begin{cases}
\int h\log h\,d\gamma,&\mu\ll\gamma,\ h=d\mu/d\gamma,\\
+\infty,&\mu\not\ll\gamma.
\end{cases}
$$
约定 $0\log0=0$。因为 $x\log x\ge-1/e$，其负部在概率空间上积分有限，故这一定义值于 $\mathbb R\cup\{+\infty\}$，不会出现无穷减无穷。由 $x\log x-x+1\ge0$ 且 $\int h\,d\gamma=1$，熵非负，仅在 $\mu=\gamma$ 时为零。对 $\mu=\rho dx$ 同样有
$$
H(\mu\mid\gamma)=\int_I \rho\log\rho\,dx+\int_I V\,d\mu+\log Z .
$$
势能项有限，因此有限相对熵恰等价于 $\int \rho\log\rho$ 有限。但此处不要求 $\rho$ 连续、严格正或者有界。

## 101.2 变分表示

**定理。** 在上述概率空间上，
$$
\boxed{
H(\mu\mid\gamma)=\sup_{\phi\in C(I;\mathbb R)}
\left[\int_I\phi\,d\mu-\log\int_I e^\phi\,d\gamma\right].
}
$$
证明：先将测试限制暂时放宽为有界 Borel 函数。若 $\mu\ll\gamma$，设 $\gamma_\phi=e^\phi\gamma/\int e^\phi d\gamma$，它和 $\gamma$ 等价，且
$$
H(\mu\mid\gamma_\phi)
=H(\mu\mid\gamma)-\int\phi\,d\mu+\log\int e^\phi d\gamma\ge0.
$$
这是通过密度比直接代入熵定义取得的等式，改动项有界，熵无穷时仍有意义。故每个测试的值不超过熵；若 $\mu\not\ll\gamma$，此上界显然。

当 $\mu\ll\gamma$，令 $\phi_n=\max(-n,\min(n,\log h))$，$h=0$ 上取 $-n$。则 $e^{\phi_n}\to h$，且 $0\le e^{\phi_n}\le h+1$，故 $\int e^{\phi_n}d\gamma\to1$。$\int\phi_n\,d\mu=\int h\phi_n\,d\gamma$，在 $h\ge1$ 部分被积项非负单调趋于 $h\log h$；在 $0<h<1$ 部分绝对值由 $-h\log h\le1/e$ 支配而收敛。因此测试值趋于 $H(\mu\mid\gamma)$（包括 $+\infty$）。若 $\mu\not\ll\gamma$，存在 Borel 集 $A$ 使 $\gamma(A)=0,\mu(A)>0$，取 $\phi_n=n1_A$，其测试值为 $n\mu(A)$，趋于无穷。故有界 Borel 测试的上确界就是熵。

从有界 Borel 函数转回连续函数：对给定有界 $\phi$，在有限 Radon 测度 $\mu+\gamma$ 下可用有统一值域界的连续函数在 $L^1$ 逼近它。具体而言，先用有界简单函数一致逼近；对每个 Borel 集，内外正则选紧集与开集使差集的 $\mu+\gamma$ 质量小，再用连续函数在该紧集等于一、开集外等于零，得到指示函数的 $L^1$ 逼近；线性组合后必要时将结果截断到原来的值域界。于是 $\int\phi_j\,d\mu\to\int\phi\,d\mu$，并因指数在共同有界区间 Lipschitz，$\int e^{\phi_j}d\gamma\to\int e^\phi d\gamma>0$，其对数也收敛。所以任一个 Borel 测试值可被连续测试逼近。证毕。

## 101.3 弱下半连续

若 $\mu_n\Rightarrow\mu$（在紧区间上狭义概率弱收敛），则对每个固定 $\phi\in C(I)$，
$$
\int\phi\,d\mu_n-\log\int e^\phi d\gamma\longrightarrow
\int\phi\,d\mu-\log\int e^\phi d\gamma.
$$
因为每个左侧值均不超过 $H(\mu_n\mid\gamma)$，取下极限再对 $\phi$ 取上确界，立即得到
$$
H(\mu\mid\gamma)\le\liminf_{n\to\infty}H(\mu_n\mid\gamma).
$$
特别对于有原子的概率极限，其熵为无穷，因此任何逼近它的概率列都必须熵趋于无穷，除非部分本来就为无穷（同样满足下极限结论）。例如用宽度 $\epsilon$ 的均匀密度逼近点质量，熵主项就是 $\log(1/\epsilon)$。在有界区间内，弱收敛与 $W_2$ 收敛等价（第79、80章的矩收敛判据，紧支撑使矩尾自动一致受控），故熵也是 $W_2$ 下半连续的。

## 101.4 有限熵概率的光滑恢复列

**引理。** 若 $\mu=\rho dx$、$H(\mu\mid\gamma)<\infty$，存在严格正 $C^\infty(I)$ 概率密度 $\rho_n$，使 $\|\rho_n-\rho\|_{L^1}\to0$ 且 $H(\rho_n dx\mid\gamma)\to H(\mu\mid\gamma)$。

证明：先对区间分成 $2^n$ 个等长子段，令 $\widetilde\rho_n$ 为在各段取 $\rho$ 平均值的非负阶梯函数。它们质量为一，且 $\widetilde\rho_n\to\rho$ 于 $L^1$：分段平均算子是 $L^1$ 收缩，对连续函数的一致逼近来自一致连续性；再用连续函数的 $L^1$ 稠密性得到一般结论。由 Jensen（$s\log s$ 凸），
$$
\int \widetilde\rho_n\log\widetilde\rho_n\le\int\rho\log\rho.
$$
势能项 $\int V\widetilde\rho_n\to\int V\rho$ 因 $V$ 有界。结合 101.3 的下半连续性，得到这些阶梯概率的熵收敛。

现在固定 $n$，把有限阶梯函数 $\widetilde\rho_n$ 延伸到实轴，在区间外分别取首末子段的常值，然后与非负、支撑在 $[-\epsilon,\epsilon]$ 的标准平滑近似恒等核卷积，所得为光滑非负且一致有界的函数；在离有限跳点正距离的点上最终等于原常值，因此在 $I$ 上几乎处处收敛且由支配收敛得到 $L^1$ 收敛。其区间质量趋于一，加入正量 $\epsilon$ 后再除以总质量，得到光滑严格正密度 $\rho_{n,\epsilon}$，对固定 $n$ 同样逐点几乎处处收敛且有统一有限上界。连续函数 $s\log s$ 在此有界值域上有界（包括零），所以熵也收敛。这一步不需要跨所有 $n$ 的统一密度上界，只对固定 $n$ 成立即可。选择 $\epsilon_n$ 足够小，使与阶梯概率的 $L^1$ 差及熵差均不超过 $1/n$，得到所需恢复序列。证毕。

## 101.5 位移凸性的无光滑推广

设 $V''\ge\kappa$，取任意具有有限相对熵的概率 $\mu_0,\mu_1$，分位函数 $Q_0,Q_1$，$Q_\lambda=(1-\lambda)Q_0+\lambda Q_1$ 为测地线（第82章）。对两个端点分别使用上述恢复序列。$L^1$ 收敛推出概率弱收敛，在紧区间上即 $W_2$ 收敛；由分位等距公式，$Q_{i,n}\to Q_i$ 于 $L^2$。因此 $Q_{\lambda,n}\to Q_\lambda$ 于 $L^2$，且端点距离也收敛。对严格正光滑密度使用第99章的位移凸性，
$$
H(\mu_{\lambda,n}\mid\gamma)\le
(1-\lambda)H(\mu_{0,n}\mid\gamma)+\lambda H(\mu_{1,n}\mid\gamma)
-\frac\kappa2\lambda(1-\lambda)W_2^2(\mu_{0,n},\mu_{1,n}).
$$
令 $n\to\infty$，左边的下极限不小于极限概率的熵，右端实际收敛，故
$$
\boxed{H(\mu_\lambda\mid\gamma)\le(1-\lambda)H(\mu_0\mid\gamma)+\lambda H(\mu_1\mid\gamma)-\frac\kappa2\lambda(1-\lambda)W_2^2(\mu_0,\mu_1).}
$$
端点熵若有一个为无穷，则开区间参数 $0<\lambda<1$ 时右侧为无穷，结论自然成立；端点本身直接取恒等式，避免使用 $0\cdot\infty$。所以扩展值熵在整个分位闭凸集上是 $\kappa$ 强凸函数（若 $\kappa<0$，相应理解为加一个二次项后凸）。

当 $\kappa>0$，第99章运输-熵界也推广：若 $\mu$ 有限熵，用恢复序列取极限得到
$$
W_2^2(\mu,\gamma)\le\frac2\kappa H(\mu\mid\gamma).
$$
若熵无穷，右侧无穷亦成立。需要导数的 Fisher 信息不等式并不能仅靠熵恢复序列自动推广，因为该序列没有同时控制 Fisher 信息；这份推广恰以熵和运输距离为界，不多作声称。

## 习题

<div data-mb-exercise="ch101-ex01">

证明扩展相对熵非负且仅参考概率取零，并证明有界 Borel 测试的对数指数变分上界。

</div>
<div data-mb-exercise="ch101-ex02">

用截断对数密度与奇异集测试分别证明变分公式的反向不等式，说明如何从 Borel 测试逼近到连续测试。

</div>
<div data-mb-exercise="ch101-ex03">

证明熵在弱概率收敛下下半连续，并对区间内宽度 $\epsilon$ 的均匀密度逼近某个点，算出熵的发散首项。

</div>
<div data-mb-exercise="ch101-ex04">

构造有限熵密度的阶梯恢复与光滑正恢复列，完整证明 $L^1$ 和熵同时收敛。

</div>
<div data-mb-exercise="ch101-ex05">

借助分位函数 $L^2$ 逼近与下半连续性推广位移凸性及运输-熵界，说明为什么不能自动得到 Fisher 信息的恢复。

</div>

[本章习题解答](SOLUTIONS.md#第一百零一章)
