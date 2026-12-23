# 第十七章　先叠方差矩阵，还是先挑每次最坏的方向

每次扰动都只沿一条坐标轴，有的沿第一轴，有的沿第二轴。若先把每次的最坏波动抽成一个数再相加，就像假定这些波动都撞在同一条轴上，明明分散的方差也会被算成集中。本章学习另一种迹指数记账方式：先把矩阵指数矩取对数并相加，最后才读总方差的最坏方向。非交换时，这个换序不能用普通指数乘法证明，关键是一个关于迹指数的凹性。得到的 Bernstein 界也分两层：偏差较小时看设计的方差，偏差大时仍须知道单次读数究竟有多长。最后用它估计有界数据的经验协方差。

## 17.1　不要把每个矩阵指数矩先压成一个数字

沿用[第十六章](16_matrix_laplace_and_hoeffding.md)的符号，假定各项独立且有界。这里直接使用 [Lieb 的迹凹性定理](https://www.sciencedirect.com/science/article/pii/000187087390011X)：固定 Hermitian $H$ 时，正定矩阵 $A$ 上的函数 $A\mapsto\operatorname{tr}\exp(H+\log A)$ 为凹函数。矩阵指数和对数均由谱分解定义。这个外部定理保留的是**整个正定矩阵**，不是逐坐标应用标量凹性。

**命题 17.1（矩阵累积指数矩）。** 对 $\theta>0$，有
$$
\mathbb E\operatorname{tr}\exp\!\left(\theta\sum_k X_k\right)
\le\operatorname{tr}\exp\!\left(\sum_k \log\mathbb E e^{\theta X_k}\right).
\tag{17.1}
$$

**证明。** 固定前 $n-1$ 项，把最后一个 $\theta X_n$ 写成 $\log(e^{\theta X_n})$。按 Lieb 凹性用条件 Jensen，至多得到把该项换成 $\log\mathbb E e^{\theta X_n}$ 的迹指数；独立性使这个新项成为确定矩阵。此后将除 $X_{n-1}$ 之外的剩余项（包括已经换成确定矩阵的最后一项）整个当成新的 $H$，再重复凹性步骤。因为 Hermitian 矩阵的加法可以交换，这个过程中只重排了和的各项，没有交换任何矩阵乘积。逐次消去即得 (17.1)。

## 17.2　用算子方差合并随机波动

设每项中心化且 $\|X_k\|_{\rm op}\le R$，其中 $R>0$。记
$$
V=\sum_k\mathbb E X_k^2,\qquad \sigma^2=\|V\|_{\rm op}.
$$
$V$ 的定义是先方后均再相加；不是把每项二阶矩读成标量之后求和。若 $\sigma^2=0$，由于各项二阶矩半正定，取迹可见每个 $X_k$ 都几乎必然为零，以下只考虑 $\sigma^2>0$。

**定理 17.2（矩阵 Bernstein 界）。** 对 $t>0$，
$$
\Pr\{\lambda_{\max}(S)\ge t\}\le d\exp\!\left[-\frac{t^2}{2(\sigma^2+Rt/3)}\right],\qquad
\Pr\{\|S\|_{\rm op}\ge t\}\le 2d\exp\!\left[-\frac{t^2}{2(\sigma^2+Rt/3)}\right].
\tag{17.2}
$$

**证明。** 对实数 $x\le R$，用指数的二阶积分余项
$$
e^{\theta x}=1+\theta x+x^2\int_0^\theta(\theta-u)e^{ux}\,du
\le1+\theta x+b(\theta)x^2,\qquad
b(\theta)=\frac{e^{\theta R}-1-\theta R}{R^2}.
$$
谱分解和中心化给 $\mathbb E e^{\theta X_k}\preceq I+b(\theta)\mathbb E X_k^2$。对正定矩阵，$\log$ 保持 Loewner 序：在标量恒等式
$$
\log x=\int_0^\infty\left(\frac1{1+s}-\frac1{x+s}\right)\,ds
$$
中按谱分解使用同一积分，逆矩阵次序反向便给出所述的次序。又 $\log(I+Q)\preceq Q$ 对 $Q\succeq0$ 可逐特征值核对，故
$\log\mathbb E e^{\theta X_k}\preceq b(\theta)\mathbb E X_k^2$。
若 $A\preceq B$，极小极大原理给每个排序特征值的次序，从而 $\operatorname{tr}e^A\le\operatorname{tr}e^B$；不必断言矩阵指数本身保持 Loewner 序。于是 (17.1) 和 (16.1) 给
$$
\Pr\{\lambda_{\max}(S)\ge t\}\le
 d\, e^{-\theta t+\sigma^2 b(\theta)}.
\tag{17.3}
$$
由 $j!\ge2\cdot3^{\,j-2}$（$j\ge2$），指数级数给 $b(\theta)\le\theta^2/[2(1-\theta R/3)]$（$0<\theta<3/R$）。取 $\theta=t/(\sigma^2+Rt/3)$，满足该范围，代入就得 (17.2) 的第一式。对 $-X_k$ 的同一界给另一侧，合并即得第二式。

直接优化 (17.3) 还得到 Bennett 形式，见练习 17.2。一个看得见的好处是，假设 $n=d$、$X_k=R\varepsilon_k e_ke_k^*$，不同项的波动分布在不同坐标，则 $V=R^2I$，$\sigma^2=R^2$，而 $\sum_k\|\mathbb EX_k^2\|_{\rm op}=dR^2$。这里的比较是**方差预算**的差别，并不声称尾界在这个例子里是锐的（实际谱范数恒为 $R$）。

## 17.3　应用：有界各向同性读数的协方差

**推论 17.3（有界样本二阶矩阵）。** 设独立同分布的 $x_1,\ldots,x_n\in\mathbb R^d$ 满足 $\mathbb E x_k x_k^\mathsf T=I$、$\|x_k\|^2\le L$。令 $\widehat \Sigma=n^{-1}\sum_k x_kx_k^\mathsf T$，即不减样本均值的二阶矩阵。若 $L>1$，则
$$
\Pr\{\|\widehat\Sigma-I\|_{\rm op}\ge\varepsilon\}
\le 2d\exp\!\left[-\frac{n\varepsilon^2}{2(L-1)+(2/3)L\varepsilon}\right]
\qquad(\varepsilon>0).
\tag{17.4}
$$
若 $L=1$，只能 $d=1$，且 $\widehat\Sigma=I$ 几乎必然。

**证明。** $\mathbb E\|x_k\|^2=d$，所以 $L\ge d$；当 $L=1$，非负变量 $\|x_k\|^2\le1$ 的均值必须是一，因而恒为一，给出退化情形。一般令 $X_k=x_kx_k^\mathsf T-I$，则 $\mathbb EX_k=0$，其谱位于 $[-1,L-1]$，故 $\|X_k\|_{\rm op}\le L$。利用秩一平方 $(x x^\mathsf T)^2=\|x\|^2x x^\mathsf T$，得到
$$
\mathbb E X_k^2=\mathbb E(\|x_k\|^2 x_k x_k^\mathsf T)-I\preceq(L-1)I .
$$
因此 $V\preceq n(L-1)I$。用 (17.2)、取 $t=n\varepsilon$ 并用 $R=L$，即得 (17.4)。

这与[第五章](05_sphere_nets_and_covariance_concentration.md)用统一次高斯常数作为输入的做法不同：高斯向量没有这样的确定长度上界，但更符合次高斯球面网的证法。反过来，若样本沿少数方向才出现但绝对长度有界，(17.4) 不要求所有方向的读数都具有小的统一次高斯常数。矩阵 Bernstein 的原始现代推导可参见 [Tropp（2012）](https://arxiv.org/abs/1004.4389)。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 取相互独立的公平符号 $\varepsilon_k$，令 $X_k=R\varepsilon_ke_ke_k^*$，$k=1,\ldots,d$。求 $S$ 的谱范数、$\mathbb E\operatorname{tr}e^{\theta S}$ 和 (17.1) 的右边；比较 (16.3) 在同一例子给的值。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 在 (17.3) 中直接对 $\theta$ 优化，令 $h(u)=(1+u)\log(1+u)-u$，推导 Bennett 指数。先固定 $R,\sigma^2>0$，比较 $t\to0$ 与 $t\to\infty$ 时指数的主阶。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 令 $x=\sqrt d\,\varepsilon e_J$，其中 $J$ 在坐标中均匀，$\varepsilon$ 是独立公平符号，$d\ge2$。求 $L$、$\mathbb E(xx^\mathsf T-I)^2$，并用每个坐标被抽中的次数写出 $\|\widehat\Sigma-I\|_{\rm op}$。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 若所有 $X_k$ 在同一个确定基中对角，并且只使用标量 Bernstein 和并界，说明为什么也能得到 (17.2)。这个证法为何不能用于基随 $k$ 变化的情形？

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 给定 $0<\delta<1$，令 $x=\log(2d/\delta)$。求使 (17.2) 的第二个右端不超过 $\delta$ 的最小阈值 $t$，并将其上界简化成 $\sqrt{2\sigma^2 x}+(2/3)Rx$。两个尺度在何处大致相当？

</div>
