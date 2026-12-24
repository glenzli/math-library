# 第三十五章　持续增大 Robin 边界的代价，最低频率为何逐渐接近固定边界

上章只在边界约束刚开启的一小段看到了首特征值的变化。若继续增大参数，会不会一直按第一阶的斜率上涨？它实际上越来越不愿让边界产生位移，所付出的边界能量也随振型变化而调整。这一章不估计某个具体圆盘的根，而直接从变分问题证明首值严格增加、严格凹，并在约束无限强时收敛到 Dirichlet 首值。最后还会看到，参数导数本身就是当前振型留在边界上的平方质量。

## 35.1 为什么严格单调，而不只是单调

沿用[上一章的 Robin 首值](34_robin_first_eigenvalue_neumann_perturbation.md) $\lambda(\beta)=\lambda_1(\beta)$，其中 $\Omega$ 有界连通 Lipschitz，$\beta\ge0$。记实 $L^2$ 归一的首特征函数为 $u_\beta$。从对应的 Rayleigh 商看，任意固定试函数的值都是 $\beta$ 的仿射非减函数，因此 $\lambda$ 非减；作为这些仿射函数的下确界，它还是凹函数。若要得到严格形式，必须排除一个极小振型同时没有边界代价。

任一非零 Robin 特征函数不能在整个边界上有零迹。若有零迹，它属于 $H_0^1(\Omega)$，零延拓 $\widetilde u$ 到整个 $\mathbb R^2$ 后仍是 $H^1$ 函数。Robin 弱方程中边界项消失，而来自全空间的紧支光滑函数限制到 $\Omega$ 可作测试，因此延拓函数在整个平面分布意义下满足 $-\Delta\widetilde u=\lambda\widetilde u$。取 Fourier 变换得 $(|\xi|^2-\lambda)\widehat{\widetilde u}(\xi)=0$。右述零因子的频率集合在二维测度为零，而变换是 $L^2$ 函数，故只能恒零，矛盾。这个论证并不需要边界上的二阶经典导数。

若 $0\le\beta_1<\beta_2$，将 $\beta_2$ 的归一极小者拿到 $\beta_1$ 试验，得到
$$
\lambda(\beta_1)\le\lambda(\beta_2)-
(\beta_2-\beta_1)\int_{\partial\Omega}|u_{\beta_2}|^2
<\lambda(\beta_2).
\tag{35.1}
$$
这已经给严格单调。再取两个不同参数之间的加权中点，若凹性取等，则在加权参数处的极小者必同时使两端 Rayleigh 商取到各自的最小值（否则加权后的不等式会严格）。同一个非零函数若满足两端的弱方程，取紧支于域内部的测试函数，两式相减就迫使两端特征值相等，与 (35.1) 矛盾。故 $\lambda$ 在有限非负区间上严格凹。

## 35.2 参数的一阶导数是边界质量

首特征空间是一维，可以选 $u_\beta$ 为非负的 $L^2$ 归一元。其理由与[Dirichlet 首特征函数](06_faber_krahn_via_level_set_rearrangement.md)类似：以绝对值替代极小者不改边界能量或梯度能量，所以绝对值仍满足弱方程。在内部由椭圆正则性及强最小值原理，它处处正；任何变号的实首特征函数都有内部的零点，因而不可能。如果首空间有两个独立函数，可以线性组合出和一个正首函数 $L^2$ 正交的非零首函数，它必变号，仍矛盾。

在有限参数附近，归一的非负首函数连续地依赖参数，至少在 $H^1$ 中如此。具体地，变分商给特征值的连续性：在正参数的内部也可直接用凹性；在零点有 $0\le\lambda(\beta)\le\beta P/A$。若 $\beta_n\to\beta_0$，对应首函数的梯度能量有统一上界，由弱 $H^1$、强 $L^2$ 紧性取极限；弱方程及迹的连续性使极限为 $\beta_0$ 的非负归一首函数。唯一性说明任意子列的极限都相同。再由 $\int|\nabla u_{\beta_n}|^2+\beta_n\int_{\partial\Omega}|u_{\beta_n}|^2=\lambda(\beta_n)$ 及弱下半连续性，梯度范数也收敛：两项均有相应下界且总和收敛到极小者的总能量（若 $\beta_0=0$，直接用非负边界项和梯度项的下界）。于是首函数强 $H^1$ 收敛，迹的平方质量也收敛。

现在在两个邻近参数上分别互用首函数作试验。对 $h>0$，
$$
\int_{\partial\Omega}|u_{\beta+h}|^2
\le\frac{\lambda(\beta+h)-\lambda(\beta)}h
\le\int_{\partial\Omega}|u_\beta|^2.
$$
用上面的连续性取极限（负 $h$ 同样交换两端），得到
$$
\lambda'(\beta)=\int_{\partial\Omega}|u_\beta|^2 .
\tag{35.2}
$$
在零点读右导数，$u_0$ 为 $1/\sqrt A$，此式给 $P/A$，与上一章的一阶系数吻合。严格凹性进一步说明随着边界代价增加，首振型在边界上的质量随参数严格减小；这是振型按代价重新选择的结果，不是把一份固定常函数一直使用。

## 35.3 强边界约束最终等价于零边界

记 $\lambda_D$ 为 Dirichlet 首值。因 $H_0^1(\Omega)$ 中的试验函数没有边界能量，Robin 首值恒不超过 $\lambda_D$。严格单调又使其趋于某个有限上界 $\lambda_\infty\le\lambda_D$。

取任意 $\beta_n\to\infty$ 及归一首函数。由总能量不超过 $\lambda_D$，梯度在 $L^2$ 中有界，且
$$
\int_{\partial\Omega}|u_{\beta_n}|^2\le \lambda_D/\beta_n\longrightarrow0.
$$
于是沿子列弱 $H^1$、强 $L^2$ 收敛到域内仍归一的 $u$，其边界迹为零，所以 $u\in H_0^1(\Omega)$。Dirichlet 变分极小值以及弱下半连续性给
$$
\lambda_D\le\int_\Omega|\nabla u|^2
\le\liminf_n\int_\Omega|\nabla u_{\beta_n}|^2
\le\lambda_\infty\le\lambda_D.
$$
等式链强制 $\lambda_\infty=\lambda_D$，且 $u$ 是归一非负的 Dirichlet 首函数。再比较梯度范数可得首函数强 $H^1$ 收敛，并有 $\beta\int_{\partial\Omega}|u_\beta|^2\to0$：总能量和纯梯度能量都趋于 $\lambda_D$，故剩下的边界项趋零。由于 Dirichlet 非负归一首函数唯一，收敛与子列选择无关。

至此，$\beta$ 从零增到无穷，最低特征值严格上升地由 Neumann 的零走向 $\lambda_D$，但其导数不断压低。比较不同形状时，弱约束端首先读出周长与面积；强约束端则读出 Dirichlet 谱。仅靠某个形状在两端的表现，不能不经证明就断言中间所有参数下的形状排序也如此。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 在 $\beta_1<\beta_2$ 时，独立用 $\beta_2$ 的归一首函数比较两个首值，并指出为什么迹零的情形必须排除。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 在 $\beta>0$ 时取两个邻近参数，互用各自的首函数作试函数，重证 (35.2)。再用它解释严格凹性和边界平方质量的关系。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 假设两个不同参数之间的凹性在一个严格加权点取等。说明为什么这意味着一个首函数满足两份弱方程，再用域内测试函数导出矛盾。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 在 $\beta\to\infty$ 时，用能量上界证明迹趋零。继而证明不仅首值趋于 Dirichlet 首值，而且 $\beta\int_{\partial\Omega}|u_\beta|^2\to0$。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 两个固定平面域面积相同，周长满足 $P_1<P_2$。用上一章的展开证明足够小的正 Robin 参数下，第一域的首值严格小于第二域。为什么这个论证不能直接推出对所有正参数的排序？

</div>

[查看本章题解](SOLUTIONS.md#第三十五章)
