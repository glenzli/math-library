# 第八十章　p-Wasserstein 收敛判据、完备性与可分性

本章证明 $W_p$ 距离下的收敛等价于弱收敛与 $p$ 阶距离矩收敛。进一步通过证明 Cauchy 序列的一致紧性以及 $p$ 阶距离矩尾部积分的一致趋零性质，建立该度量空间的完备性与可分性。

## 80.1 p 阶距离矩收敛与尾部积分判据

继续设 $(M,d)$ 为非空完备可分度量空间，$1\le p<\infty$，$o\in M$，令 $r(x)=d(o,x)$。若 $W_p(\mu_n,\mu)\to0$，则 $W_1\le W_p$ 及第78章给 $\mu_n\Rightarrow\mu$。又由三角不等式和到确定点的公式，

$$
\left|\left(\int r^p\,d\mu_n\right)^{1/p}-\left(\int r^p\,d\mu\right)^{1/p}\right|\le W_p(\mu_n,\mu).
$$

所以 $p$ 阶矩收敛至极限测度的相应距离矩。

反过来先假定弱收敛及 $p$ 阶矩收敛。对每个 $R>0$，由于 $r^p\wedge R^p$ 连续有界，$\int(r^p-R^p)_+\,d\mu_n\to\int(r^p-R^p)_+\,d\mu$。在 $r>2R$ 时，

$$
r^p\le\frac{1}{1-2^{-p}}(r^p-R^p)_+\le2(r^p-R^p)_+.
$$

如第78章的截断论证，先取充分大的 $R$ 使极限测度的尾部积分任意小，再控制指标充分大的 $n$，最后同时估计前面有限个 $n$ 的尾部积分，得到

$$
\lim_{R\to\infty}\sup_n\int_{\{r>R\}}r^p\,d\mu_n=0.
$$

对具有此统一矩尾的弱收敛序列，即使只知极限为概率测度，仍可得 $\int r^p\,d\mu<\infty$：对每个 $R$，弱收敛给截断积分收敛，由统一矩尾选取充分大的 $R_0$ 使全部 $\int_{r>R_0}r^p\,d\mu_n<1$，从而 $\sup_n\int r^p\,d\mu_n\le R_0^p+1$，该界也控制全部极限截断矩，再用单调收敛。随后两组截断积分误差均可任意小，推出矩收敛。故在弱收敛前提下，矩收敛和统一矩尾等价（矩收敛的含义包括有限极限矩）。

## 80.2 利用连续性集合的有限值量化

现在设 $\mu_n\Rightarrow\mu$ 且有统一 $p$ 阶矩尾。将 $\mu$ 一并加入测度族 $\mathcal F$，则矩尾仍统一；由弱收敛，整个测度族在 Polish 空间上一致紧。给定 $\epsilon>0$，先找 $R\ge1$ 使 $\sup_{\eta\in\mathcal F}\int_{\{r>R\}}r^p\,d\eta<\epsilon^p/2$，再找紧集 $K$（必要时加入基点以保证非空）使 $\sup_{\eta\in\mathcal F}\eta(M\setminus K)<\epsilon^p/(2R^p)$。于是 $\sup_{\eta\in\mathcal F}\int_{M\setminus K}r^p\,d\eta<\epsilon^p$。

取 $K$ 的有限 $\epsilon$-网 $z_1,\ldots,z_m$，对每个中心选开球 $B_i=B(z_i,t_i)$，半径 $\epsilon<t_i<2\epsilon$ 且 $\mu(\partial B_i)=0$。这样的半径存在：不同半径的距离球面互不相交，具有正 $\mu$ 测度的球面至多可数个；球的边界包含于相应球面中。定义划分

$$
A_i=B_i\setminus\bigcup_{j<i}B_j,\quad 1\le i\le m,\qquad A_0=M\setminus\bigcup_{i=1}^m B_i.
$$

各单元的边界均包含于有限球边界的并，故均为 $\mu$ 的零测集。映射 $P(x)=z_i$（$x\in A_i,i>0$），$P(x)=o$（$x\in A_0$）。因 $A_0\subset M\setminus K$ 且 $A_0^c$ 内各点到相应网点的距离不超过 $2\epsilon$，而 $A_0$ 上的误差为 $r(x)$，对任一 $\eta\in\mathcal F$，

$$
W_p(\eta,P_\#\eta)^p\le\int d(x,Px)^p\,d\eta(x)
\le(2^p+1)\epsilon^p.
$$

这里耦合取 $(x,Px)$ 的分布。由弱收敛及单元边界为零测集，各单元的 $\mu_n$ 测度趋于其 $\mu$ 测度；即便有重复网点，将相同网点的质量相加仍收敛。记量化空间的有限直径为 $D$，两个离散分布可以先在各点保留两分布在该点的公共质量，再将剩余两测度的乘积除以其共同剩余质量（若该质量为正），得到剩余耦合。未匹配质量等于全变差距离 $t_n=\tfrac12\sum_z|P_\#\mu_n(\{z\})-P_\#\mu(\{z\})|$，故

$$
W_p(P_\#\mu_n,P_\#\mu)\le D\,t_n^{1/p}\longrightarrow0.
$$

若两离散分布相同，则无需构造剩余质量的耦合。由三角不等式，

$$
\limsup_n W_p(\mu_n,\mu)\le2(2^p+1)^{1/p}\epsilon.
$$

让 $\epsilon$ 任意小，故距离趋于零。由 80.1 与本证明，$W_p$ 收敛等价于弱收敛加 $p$ 阶矩收敛，也等价于弱收敛加统一 $p$ 阶矩尾。

## 80.3 Cauchy 序列的紧性

设 $(\mu_n)$ 为 $W_p$-Cauchy 序列。下面证明该序列一致紧，而不要求闭有界集为紧集。固定 $0<\epsilon<1$，选 $\delta_k=2^{-k}$。对每个 $k\ge1$，选 $N_k$ 使所有 $n\ge N_k$ 满足 $W_p(\mu_n,\mu_{N_k})^p<\epsilon 2^{-k-2}\delta_k^p$。在 $\mu_{N_k}$ 下找紧集 $L_k$ 使 $\mu_{N_k}(L_k)>1-\epsilon 2^{-k-2}$。

对任一 $n\ge N_k$，取其与 $\mu_{N_k}$ 的最优耦合。若 $y\in L_k$ 且 $d(x,y)\le\delta_k$，则 $x$ 属于 $L_k$ 的闭 $\delta_k$ 邻域。由 Markov 不等式与并集界，$x$ 属于邻域补集的概率小于 $\epsilon 2^{-k-1}$。对于 $n<N_k$ 的有限个测度，分别取测度大于 $1-\epsilon 2^{-k-1}$ 的紧集，并与 $L_k$ 合并成紧集 $K_k$。这样

$$
\inf_n\mu_n(\{d(x,K_k)\le\delta_k\})\ge1-\epsilon 2^{-k-1}.
$$

令 $K=\bigcap_{k\ge1}\{d(x,K_k)\le\delta_k\}$。它闭，且由并集界 $\inf_n\mu_n(K)\ge1-\epsilon/2$。对任意覆盖半径 $\eta>0$，选 $k$ 使 $\delta_k<\eta/3$，再取 $K_k$ 的有限 $\eta/3$ 网；由于紧集上到该紧集的距离可由其内一点实现，这些网点的 $\eta$ 球可覆盖 $K$。因而 $K$ 全有界；由给定度量 $d$ 的完备性，该闭子集亦完备，结合全有界性即知其紧。于是每个 $\epsilon$ 对应对全体测度同时具有所需质量下界的一个紧集。这就证明一致紧性。

## 80.4 Cauchy 序列的矩尾、完备性与可分性

给定 $\epsilon>0$，选 $N$ 使 $W_p(\mu_n,\mu_N)\le\epsilon$ 对 $n\ge N$ 成立。在相应最优耦合中，$r(x)\le d(x,y)+r(y)$，故

$$
(r(x)-R)_+\le d(x,y)+(r(y)-R)_+.
$$

取 $L^p$ 范数并使用 Minkowski，得到

$$
\|(r-R)_+\|_{L^p(\mu_n)}
\le\epsilon+\|(r-R)_+\|_{L^p(\mu_N)},\qquad n\ge N.
$$

极限 $R\to\infty$ 时，$\mu_N$ 的尾范数趋零；对有限多个 $n<N$ 也如此。又 $r\mathbf1_{\{r>2R\}}\le2(r-R)_+$，所以统一 $p$ 阶矩尾成立（先令 $R\to\infty$，再令 $\epsilon\to0$）。

由 80.3 的一致紧性和 Prokhorov 定理，存在弱收敛子列，设弱极限为 $\mu$。统一矩尾与 80.1 给 $\mu\in\mathcal P_p(M)$；80.2 的判据表明该子列按 $W_p$ 收敛。结合原序列的 Cauchy 性和三角不等式，全序列按 $W_p$ 收敛到 $\mu$。故 $(\mathcal P_p(M),W_p)$ 完备。

下面证明可分性：在可数稠密点集（加入 $o$）上取具有有限支撑、各点质量均为有理数的概率测度，其集合可数。对任意 $\mu$，先用稠密点集中的有限网覆盖适当紧集，将紧集外的点映至基点 $o$，由 $p$ 阶矩尾部积分估计使量化误差任意小，再以各坐标为非负有理数且总和为一的权重向量逼近所得有限权重；后一步的运输距离由有限空间的全变差界控制。故这个可数集合稠密。综上，这一概率测度空间也是 Polish 空间。

## 80.5 习题

<div data-mb-exercise="ch80-ex01">

在弱收敛前提下证明 $p$ 阶矩收敛和统一矩尾等价；证明在统一矩尾下弱极限确实具有有限 $p$ 阶矩。

</div>

<div data-mb-exercise="ch80-ex02">

证明有限量化可选取边界为极限测度零集的单元，并获得 $(2^p+1)\epsilon^p$ 的量化成本控制。由有限点上的未匹配质量证明弱收敛加统一矩尾推出 $W_p$ 收敛。

</div>

<div data-mb-exercise="ch80-ex03">

证明 $W_p$-Cauchy 序列一致紧，说明尺度趋零的闭邻域之交为何为紧集，即使单个闭邻域未必紧。

</div>

<div data-mb-exercise="ch80-ex04">

证明 $W_p$-Cauchy 序列具有统一矩尾；结合上一题与收敛判据证明完备性。说明三角不等式中为何使用距离矩的 p 次方根，而非未经开方的运输成本。

</div>

<div data-mb-exercise="ch80-ex05">

证明 $\mathcal P_p(M)$ 可分。再对实线概率 $\mu_n=(1-n^{-\theta})\delta_0+n^{-\theta}\delta_n$（$\theta>0$）计算 $W_p(\mu_n,\delta_0)$，判断何时弱收敛但不按 $W_p$ 收敛。

</div>

[本章习题解答](SOLUTIONS.md#第八十章)
