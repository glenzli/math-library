# 第二章　怎样从相容的局部模型读出分布

给一个观测窗口选定中心 $x$，模型会把该点的符号表 $F(x)$ 变成一个分布 $\Pi_xF(x)$。移到附近的中心，得到的分布一般会变。于是有两个问题。一是这些局部读数若都近似同一个分布，究竟能否把它唯一认出。二是从局部符号出发，怎样实际找出这个分布。在多项式模型里，第二个问题可以用常数系数直接解决。

## 2.1　局部表达的相容性

固定[第一章](01_polynomial_models_and_scaling.md)的尺度 $\mathfrak s$、正则结构、模型 $(\Pi,\Gamma)$、测试类 $\mathcal B^r$ 和缩放 $\varphi_x^\lambda$。对实数 $\gamma$，一个**局部模型化分布**是映射 $F\colon\mathbb R^d\to T_{<\gamma}$，满足以下条件。对每个紧集 $K$ 存在 $C_K<\infty$，对每个 $\beta\in A$ 且 $\beta<\gamma$、每个 $x\in K$ 都有 $\|F(x)_\beta\|_\beta\le C_K$，并且

$$
\|(F(x)-\Gamma_{xy}F(y))_\beta\|_\beta
\le C_K |x-y|_{\mathfrak s}^{\gamma-\beta}
\qquad(x,y\in K,\ 0<|x-y|_{\mathfrak s}\le1).
$$

由于结构群只降次数，$T_{<\gamma}$ 被每个 $\Gamma$ 保持。可直接比较其层分量。若没有低于 $\gamma$ 的层，$F$ 就是零映射。第一章的加权 Taylor 数据在 $\gamma=m+1$ 时给出例子，因为截断到 $m$ 正好保留低于 $m+1$ 的整数次数。

给定 $F$，若存在 $u\in\mathcal D'(\mathbb R^d)$，使对每个紧集 $K$ 有 $C'_K<\infty$ 满足

$$
|\langle u-\Pi_xF(x),\varphi_x^\lambda\rangle|
\le C'_K\lambda^\gamma
\quad
(x\in K,\ 0<\lambda\le1,\ \varphi\in\mathcal B^r),
$$

就称 $u$ 为 $F$ 的一个**重构**。同一个 $u$ 要在所有局部窗口下符合这个估计。指数 $\gamma>0$ 时，缩小窗口会压低可容许的绝对误差。这给唯一性提供了一个可以直接用到分布上的条件。

## 2.2　用平滑核证明正指数唯一性

**定理 2.1（正指数下的重构唯一性）。** 若 $\gamma>0$，在固定模型下，同一局部模型化分布的两个重构相同。更一般地，若 $w\in\mathcal D'(\mathbb R^d)$ 对每个紧集 $K$ 满足

$$
\sup_{x\in K,\ \varphi\in\mathcal B^r}|\langle w,\varphi_x^\lambda\rangle|
\le C_K\lambda^\gamma
\qquad(0<\lambda\le1),
$$

则 $w=0$。

**证明。** 取一个偶对称、非负的光滑函数 $\rho$，支撑在 $|x|_{\mathfrak s}<1$ 内，且 $\int_{\mathbb R^d}\rho(x)\,\mathrm dx=1$。例如取 $d$ 个相同的一维偶对称紧支撑光滑核的乘积，并归一化。令 $M=\max(1,\|\rho\|_{C^r})$，其中 $\|\rho\|_{C^r}=\max_{|j|_1\le r}\|\partial^j\rho\|_\infty$。于是 $\rho/M\in\mathcal B^r$。令

$$
\rho_\lambda(z)=\lambda^{-S}\rho(D_{\lambda^{-1}}z),\qquad
w_\lambda(x)=\langle w,\rho_\lambda(x-\cdot)\rangle.
$$

偶对称给出 $\rho_\lambda(x-\cdot)=\rho_x^\lambda$，故 $|w_\lambda(x)|\le M C_K\lambda^\gamma$ 对所有 $x\in K$ 成立。对固定 $\lambda$，当 $x$ 在一个紧邻域内移动时，核的支撑包含在一个共同紧集里，平移的差商及各阶导数在该紧集上一致收敛到相应的核导数。由分布在紧支撑测试上的连续性，$w_\lambda$ 是光滑函数。

给定任意 $\psi\in C_c^\infty(\mathbb R^d)$，取 $K=\operatorname{supp}\psi$。由卷积公式，

$$
\int_{\mathbb R^d}w_\lambda(x)\psi(x)\,\mathrm dx
=\langle w,\psi*\rho_\lambda\rangle,\qquad
(\psi*\rho_\lambda)(z)=\int_{\mathbb R^d}\psi(x)\rho_\lambda(z-x)\,\mathrm dx .
$$

为核对这个等式，把右侧定义卷积的积分用包含 $K$ 的有限长方体上的 Riemann 和近似。对 $z$ 的每一阶导数，被积函数都在 $(x,z)$ 的共同紧集上一致连续，积分及其和式在 $z$ 方向有共同紧支撑。因此和式在该测试空间内收敛，可以对每一项取分布配对再取极限。偶对称使每一项使用的核等于左侧的核。

当 $\lambda\downarrow0$ 时，卷积测试函数的支撑保持在 $K+[-1,1]^d$。对每个多重指标 $j$，用换元与 $\int\rho=1$ 得

$$
\partial^j(\psi*\rho_\lambda)(z)-\partial^j\psi(z)
=\int_{\mathbb R^d}
\bigl(\partial^j\psi(z-D_\lambda v)-\partial^j\psi(z)\bigr)
\rho(v)\,\mathrm dv .
$$

差在 $z$ 上一致趋零，因为导数一致连续，且 $D_\lambda v$ 在核的支撑内一致趋向零。分布配对遂有 $\langle w,\psi*\rho_\lambda\rangle\to\langle w,\psi\rangle$。另一方面，卷积等式的左侧由 $M C_K\lambda^\gamma\|\psi\|_{L^1}$ 控制，趋向零。所以 $\langle w,\psi\rangle=0$ 对所有测试成立。取 $w$ 为两个重构之差，局部估计由两条重构误差相加得到，因而两者相同。

这个论证只需要局部读数在每个紧集上的统一衰减。它不要求直接给分布取点值，也不需要先构造一般模型下的重构。

## 2.3　多项式模型的重构可以直接写出

若 $\Pi_x$ 把符号变成真正的多项式，在 $x$ 点读它的值恰好取出常数项。模型化分布的换中心条件还提供了把这一规则用于所有点所需的误差控制。

**定理 2.2（多项式模型的重构存在性）。** 设 $(\Pi,\Gamma)$ 为命题 1.1 的任意截断多项式模型，$\gamma>0$，$F$ 是上述局部模型化分布。写 $F(z)_0=f(z)\mathbf1$。则 $f$ 连续，由 $f$ 所定义的分布是 $F$ 的唯一重构。

**证明。** $\gamma>0$ 保证常数层在 $T_{<\gamma}$ 内。任取中心 $x$，相对点 $z$ 满足 $|z-x|_{\mathfrak s}\le1$ 时，平移公式给出

$$
(\Gamma_{zx}F(x))_0=(\Pi_x F(x))(z)\mathbf1 .
$$

故在含有二者的紧集上，可把模型化分布估计用在常数层，得到

$$
|f(z)-(\Pi_x F(x))(z)|\le C_K |z-x|_{\mathfrak s}^\gamma.
$$

$z=x$ 时误差为零，因为 $(\Pi_x F(x))(x)=f(x)$。取一个含 $x$ 的固定紧邻域 $K$，让 $z$ 在其中趋于 $x$。此时右侧用同一个常数 $C_K$ 并趋于零，且该局部多项式在 $z=x$ 连续。因此 $f$ 连续，可定义正则分布。

若中心 $x$ 限制在紧集 $K$，测试函数 $\varphi_x^\lambda$ 的支撑包含在 $K+[-1,1]^d$ 内，且每个支撑点满足 $|z-x|_{\mathfrak s}\le\lambda$。取扩大的紧集上同一个常数，得

$$
|\langle f-\Pi_xF(x),\varphi_x^\lambda\rangle|
\le C_{K+[-1,1]^d}\lambda^\gamma\|\varphi_x^\lambda\|_{L^1}
\le 2^d C_{K+[-1,1]^d}\lambda^\gamma .
$$

这正是重构估计，唯一性由定理 2.1 给出。

例如取尺度 $(2,1)$，且截断至少保留二阶。对 $g(t,x)=t+x^2$，在 $(a,b)$ 的表达式为 $F(a,b)=(a+b^2)\mathbf1+2bV+U+V^2$。把 $U,V$ 分别实现为 $t-a,x-b$，便在整个实空间得到 $g$。由多项式的换中心公式，$F(x)-\Gamma_{xy}F(y)=0$，所以可以用 $\gamma=3$，误差在每一尺度都为零。

同样的尺度下取 $\gamma=2$ 与 $F(t,x)=|t|\mathbf1$，则 $F$ 的零层误差至多是 $|t-s|\le |(t,x)-(s,y)|_{\mathfrak s}^2$，其他保留层的误差为零。定理给出的重构是 $|t|$，尽管在 $t=0$ 没有普通时间导数。这个例子把指数 $2$ 的含义落到了实际窗口上：它容许一阶时间差，因为时间位移自身就是该尺度的平方。

## 2.4　误差不消失时的自由度

在任意固定模型中取 $F=0$，再取 $\gamma\le0$。零分布和常数分布 $1$ 都是重构。对后者有

$$
|\langle 1,\varphi_x^\lambda\rangle|
=\left|\int \varphi(z)\,\mathrm dz\right|
\le 2^d\le 2^d\lambda^\gamma
\qquad(0<\lambda\le1).
$$

两者给出的分布不同。更一般地，已有重构可以加上任一局部有界的可测函数，因为每个紧集扩大后函数仍有一个共同上界，乘测试函数的 $L^1$ 范数即可。

这个端点也会出现在逐尺度的累积误差里。设一列近似 $u_n$ 是局部有界函数，若在每个紧集上相邻之差的上确界范数至多是 $C_K2^{-n\gamma}$，则 $\gamma>0$ 时几何级数给出局部一致收敛。若 $\gamma=0$，取非零 $\eta\in C_c^\infty(\mathbb R^d)$ 和 $u_n=\sum_{k=1}^n k^{-1}\eta$。相邻之差甚至趋于零，但

$$
\langle u_n,\eta\rangle
=\left(\sum_{k=1}^n\frac1k\right)\int_{\mathbb R^d}\eta(z)^2\,\mathrm dz
\longrightarrow+\infty .
$$

因此仅控制每一层的误差大小，在临界处也不保证分布极限。这一例子检验的是逐尺度误差的求和。具体模型若提供相消、额外的可和权重或更强正则性，还需把这些结构写进估计里。

## 习题

<div data-mb-exercise="reg-02-01">

**2.1　由相容性读出导数。** 一维各向同性尺度中取 $\gamma=3/2$，多项式模型保留一次项。令 $F(x)=a(x)\mathbf1+b(x)X$。证明 $F$ 是局部模型化分布当且仅当 $a$ 局部属于 $C^{1,1/2}$ 且 $b=a'$。这里 $C^{1,1/2}$ 指一阶导数局部 $1/2$-Hölder。写出重构。

</div>

<div data-mb-exercise="reg-02-02">

**2.2　一个点的测试量级。** 在任意尺度 $\mathfrak s$ 中，令 $w=c\delta_0+b$，其中 $c,b\in\mathbb R$，$\delta_0$ 是零点的 Dirac 分布。分类哪些 $\gamma\in\mathbb R$ 使 $w$ 满足定理 2.1 中的局部测试界。分别考虑 $c\ne0$、$c=0$ 且 $b\ne0$、以及二者都为零。

</div>

<div data-mb-exercise="reg-02-03">

**2.3　无幂次的衰减也能辨认分布。** 设 $w$ 的局部测试界从 $C_K\lambda^\gamma$ 换成 $C_K/\log(e/\lambda)$。证明 $w=0$。再用 2.4 节的方式构造相邻差满足上界 $C_K/(n+1)$、但仍未在分布意义收敛的序列，说明这两个收敛问题为什么有不同答案。

</div>

<div data-mb-exercise="reg-02-04">

**2.4　测到真正的三阶余项。** 对 $f(t,x)=e^t+x^3$ 取尺度 $(2,1)$，用加权次数至多二的 Taylor 数据定义 $F$，取 $\gamma=3$。写出重构。再证明以 $(0,0)$ 为中心，有一个固定测试函数可使归一化余项 $\lambda^{-3}\langle f-\Pi_0 F(0),\varphi_0^\lambda\rangle$ 收敛到非零值。

</div>

<div data-mb-exercise="reg-02-05">

**2.5　偶核近似测试函数的速率。** 设 $w\in\mathcal D'(\mathbb R^d)$、$\psi\in C_c^\infty(\mathbb R^d)$，$\rho$ 为定理 2.1 证明中所取的核。记 $s_{\min}=\min_i s_i$。利用偶对称和 Taylor 公式证明，对固定 $\psi$ 有 $|\langle w,\psi*\rho_\lambda-\psi\rangle|\le C\lambda^{2s_{\min}}$。说明常数从哪里来。

</div>
