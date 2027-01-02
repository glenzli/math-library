# 第七十四章　多维坐标随机序与单调耦合

有限偏序集上的随机序等价于单调耦合存在性。本章将该结论推广至 $\mathbb R^d$ 上的坐标偏序。证明利用同一个有限值保序映射近似两边缘分布，通过有限随机序获得单调耦合，并由一致紧性及有序对集合的闭性得到极限耦合。与鞅耦合不同，该证明不要求边缘分布具有有限一阶矩。

## 74.1 坐标随机序及单调耦合

在 $\mathbb R^d$ 上定义 $x\le y$ 当且仅当每个坐标 $x_i\le y_i$。对 Borel 概率测度 $\mu,\nu$，写 $\mu\preceq_{\rm st}\nu$ 若对每个有界 Borel 递增函数 $h$ 有

$$
\int h\,d\mu\le\int h\,d\nu.
$$

该定义等价于对每个 Borel 上集 $U$ 的质量比较 $\mu(U)\le\nu(U)$。必要性由上集的指标函数得到。反之，先给有界 $h$ 加常数使其非负，对所得非负函数应用分层积分公式（此处仍以 $h$ 表示平移后的函数）

$$
\int h\,d\mu=\int_0^\infty\mu(\{h>t\})dt
$$

（由 Tonelli 定理得到），其中对递增函数其超水平集为 Borel 上集。常数的积分两侧相等，故原比较成立。

单调耦合为乘积空间 $\mathbb R^d\times\mathbb R^d$ 上的联合概率测度 $\gamma$，边缘为 $\mu,\nu$，且

$$
\gamma(C)=1,\qquad C=\{(x,y):x_i\le y_i,\ 1\le i\le d\}.
$$

其中 $C$ 是闭集。若存在这样的耦合，则对任意有界 Borel 递增函数 $h$，不等式 $h(x)\le h(y)$ 在 $\gamma$ 几乎处处成立，取积分即得随机序。下面证明反向蕴含。

## 74.2 保序的有限值网格映射

给定正整数 $k$，定义单坐标离散化

$$
q_k(t)=\max\bigl(-k,\min(k,\lfloor kt\rfloor/k)\bigr).
$$

该函数是 Borel 可测、非递减且值域有限。对固定 $t$，当 $k>|t|+1$ 时无需截断，且 $q_k(t)\to t$。逐坐标定义 $Q_k(x)=(q_k(x_1),\ldots,q_k(x_d))$，其值域为有限网格 $P_k$，按坐标偏序比较；$Q_k$ 是保序映射并逐点趋于恒等映射。

设 $\mu\preceq_{\rm st}\nu$，并令 $\mu_k=(Q_k)_*\mu,\nu_k=(Q_k)_*\nu$。对任意 $P_k$ 上递增函数 $\varphi$，复合 $\varphi\circ Q_k$ 是有界 Borel 递增函数，因此

$$
\int_{P_k}\varphi\,d\mu_k=\int\varphi\circ Q_k\,d\mu
\le\int\varphi\circ Q_k\,d\nu=\int_{P_k}\varphi\,d\nu_k.
$$

所以两有限分布满足上一章的随机序；故存在单调耦合 $\gamma_k$，视其为 $\mathbb R^{2d}$ 上的 Borel 概率测度，满足边缘 $\mu_k,\nu_k$ 且 $\gamma_k(C)=1$。另一方面对每个有界连续 $h$，$h(Q_k(x))$ 逐点趋于 $h(x)$ 并一致有界，由支配收敛，

$$
\mu_k\Rightarrow\mu,\qquad \nu_k\Rightarrow\nu.
$$

这里同一个保序映射同时量化两边缘分布，无须像凸序证明中那样采用两个方向不同的离散化。和凸序所用的保持均值的离散化不同，随机序只需保序映射。

## 74.3 联合测度的一致紧性及偏序关系的闭性

由边缘弱收敛，两族边缘测度一致紧。亦可直接由网格映射验证：对 $k>R+1$，若 $x\in[-R,R]^d$，则 $Q_k(x)\in[-R-1,R+1]^d$；取充分大的 $R$，使原边缘在相应紧方盒之外的概率任意小，即控制所有充分大 $k$ 的离散边缘，再扩大方盒以包含有限个初始 $k$ 的网格。因此对任意 $\epsilon>0$ 可选择两个紧集 $K_1,K_2$，使得

$$
\sup_k\mu_k(K_1^c)<\epsilon/2,\qquad
\sup_k\nu_k(K_2^c)<\epsilon/2.
$$

于是

$$
\gamma_k((K_1\times K_2)^c)
\le\mu_k(K_1^c)+\nu_k(K_2^c)<\epsilon,
$$

即联合测度族一致紧。由 Prokhorov 紧性定理抽取 $\gamma_{k_j}\Rightarrow\gamma$。对仅依赖一个坐标的有界连续测试函数 $h(x)$、$h(y)$，边缘弱收敛即知极限边缘为 $\mu,\nu$。

有序对集合 $C$ 是闭集，Portmanteau 定理给

$$
1=\limsup_j\gamma_{k_j}(C)\le\gamma(C)\le1.
$$

故 $\gamma(C)=1$，由此得到多维坐标随机序定理：

$$
\boxed{\mu\preceq_{\rm st}\nu
\quad\Longleftrightarrow\quad
\exists(X,Y)\text{ 具有边缘 }\mu,\nu,\ X\le Y\text{ 几乎处处}.}
$$

这个证明不要求 $\mu,\nu$ 可积。和第72章的鞅条件相比，约束 $C$ 是联合测度集中于闭集的约束，因此可以由 Portmanteau 定理传递至弱极限；而鞅条件涉及一阶矩积分，通常还须控制无界测试函数的尾部积分。因此两种耦合的极限论证所需条件不同。

## 74.4 实线分位耦合与多维边缘条件

当 $d=1$，开射线 $(t,\infty)$ 为上集，所以随机序给出

$$
F_\mu(t)=\mu((-\infty,t])\ge F_\nu(t)\qquad(t\in\mathbb R).
$$

反过来若各分布函数满足这个方向的不等式，取第45章定义的分位数 $q_\mu(u)=\inf\{t:F_\mu(t)\ge u\}$，对 $0<u<1$，分位数为有限实数；由分布函数的右连续性有 $q_\mu(u)\le t$ 当且仅当 $u\le F_\mu(t)$，因为 $\{t:F_\nu(t)\ge u\}\subseteq\{t:F_\mu(t)\ge u\}$，有 $q_\mu(u)\le q_\nu(u)$。取同一个均匀随机变量 $U\sim\mathrm{Unif}(0,1)$，令 $X=q_\mu(U),Y=q_\nu(U)$，则具有正确边缘且 $X\le Y$。从而得到实线随机序的分位耦合表示。

在多维情形，若存在单调耦合，每个坐标的边缘分布也具有一维随机序。但反向不成立，第73章的四点例子已经给出各坐标边缘相同但联合分布不可比较的实例。若假定各坐标一阶绝对矩均有限，且 $\mu\preceq_{\rm st}\nu$，那么任意坐标单调耦合都满足 $\mathbb E Y_i-\mathbb E X_i=\mathbb E(Y_i-X_i)\ge0$。特别若各坐标均值恰相等，则各非负差均为零，故 $Y=X$ 几乎处处、$\mu=\nu$。这表明随机序与凸序的区别：凸序要求均值相同且允许非平凡鞅耦合，而一阶可积的随机序若其联合分布不同，则至少一个坐标的均值不同。

## 74.5 习题

<div data-mb-exercise="ch74-ex01">

证明多维随机序的上集比较与有界 Borel 递增函数积分比较等价，明确在分层积分论证中如何处理可能取负值的函数。

</div>

<div data-mb-exercise="ch74-ex02">

验证 $q_k$ 的保序性、有限值域及逐点收敛，从而证明 $\mu_k$ 与 $\nu_k$ 保持随机序并各自弱收敛到原分布。

</div>

<div data-mb-exercise="ch74-ex03">

证明单调离散耦合族一致紧，并证明抽取的任意联合弱极限均具有正确边缘和集中于有序对闭集。解释为何这个过程不需要矩尾估计。

</div>

<div data-mb-exercise="ch74-ex04">

在 $d=1$ 时证明随机序与 $F_\mu\ge F_\nu$ 等价，并构造共同均匀变量的分位耦合。

</div>

<div data-mb-exercise="ch74-ex05">

证明一阶可积分布在坐标随机序且各坐标均值相等时必相等。用有限实数分布举例说明凸序及随机序不互相一般蕴含。

</div>

[本章习题解答](SOLUTIONS.md#第七十四章)
