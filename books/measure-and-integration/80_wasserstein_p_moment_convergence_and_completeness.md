# 第八十章　p-Wasserstein 收敛判据、完备性与可分性

第79章证明 $W_p$ 是一般 Polish 空间上有限 $p$ 阶矩概率测度的距离。为在运输距离下取极限，还要明确它是否完备，以及怎样把弱收敛转成这个距离中的收敛。本章的关键是使用 $p$ 阶矩尾，并证明即使闭球不紧，Cauchy 序列仍具有足够强的紧性。

## 80.1 必要条件与统一矩尾

继续设 $1\le p<\infty$，令 $r(x)=d(o,x)$。若 $W_p(\mu_n,\mu)\to0$，则 $W_1\le W_p$ 及第78章给 $\mu_n\Rightarrow\mu$。又由三角不等式和到确定点的公式，

$$
\left|\left(\int r^p\,d\mu_n\right)^{1/p}-\left(\int r^p\,d\mu\right)^{1/p}\right|\le W_p(\mu_n,\mu).
$$

所以 $p$ 阶矩趋于极限的矩。

反过来先假定弱收敛及 $p$ 阶矩收敛。对每个 $R>0$，由于 $r^p\wedge R^p$ 连续有界，$\int(r^p-R^p)_+\,d\mu_n\to\int(r^p-R^p)_+\,d\mu$。在 $r>2R$ 时，

$$
r^p\le\frac{1}{1-2^{-p}}(r^p-R^p)_+\le2(r^p-R^p)_+.
$$

如第78章的截断论证，先令 $R$ 大，使极限测度的尾部小，再控制充分大 $n$，最后同时处理有限多个剩余 $n$，得到

$$
\lim_{R\to\infty}\sup_n\int_{\{r>R\}}r^p\,d\mu_n=0.
$$

对具有此统一矩尾的弱收敛序列，若极限事先仅知为概率测度，也有 $\int r^p\,d\mu<\infty$：对每个 $R$，弱收敛给截断积分收敛，一致有界的原矩给上界，再用单调收敛。随后两侧截断误差均小，推出矩收敛。故在弱收敛前提下，矩收敛和统一矩尾等价（矩收敛的含义包括有限极限矩）。

## 80.2 具有连续单元的有限量化

现在设 $\mu_n\Rightarrow\mu$ 且有统一 $p$ 阶矩尾。将 $\mu$ 一并加入测度族 $\mathcal F$，则矩尾仍统一；由弱收敛，整个测度族在 Polish 空间上一致紧。给定 $\epsilon>0$，先找 $R\ge1$ 使 $\sup_{\eta\in\mathcal F}\int_{\{r>R\}}r^p\,d\eta<\epsilon^p/2$，再找紧集 $K$ 使 $\sup_{\eta\in\mathcal F}\eta(M\setminus K)<\epsilon^p/(2R^p)$。于是 $\sup_{\eta\in\mathcal F}\int_{M\setminus K}r^p\,d\eta<\epsilon^p$。

取 $K$ 的有限 $\epsilon$-网 $z_1,\ldots,z_m$，对每个中心选开球 $B_i=B(z_i,t_i)$，半径 $\epsilon<t_i<2\epsilon$ 且 $\mu(\partial B_i)=0$。这种半径存在：不同半径的距离球面互不相交，正 $\mu$ 质量的球面至多可数个；球的边界包含于相应球面中。定义划分

$$
A_i=B_i\setminus\bigcup_{j<i}B_j,\quad 1\le i\le m,\qquad A_0=M\setminus\bigcup_{i=1}^m B_i.
$$

各单元的边界均包含于有限球边界的并，故为 $\mu$ 零集。映射 $P(x)=z_i$（$x\in A_i,i>0$），$P(x)=o$（$x\in A_0$）。因 $A_0\subset M\setminus K$ 且其外点到网点最多 $2\epsilon$，对任一 $\eta\in\mathcal F$，

$$
W_p(\eta,P_\#\eta)^p\le\int d(x,Px)^p\,d\eta(x)
\le(2^p+1)\epsilon^p.
$$

这里耦合取 $(x,Px)$ 的分布。各单元的 $\mu_n$ 质量因弱收敛及边界零质量而趋于 $\mu$ 质量；即便有重复网点，合并同点质量仍收敛。记量化空间的有限直径为 $D$，两个离散分布可以先在各点匹配最小的同点质量，再任意耦合剩余质量。未匹配质量恰等于全变差距离 $t_n=\tfrac12\sum_z|P_\#\mu_n(\{z\})-P_\#\mu(\{z\})|$，故

$$
W_p(P_\#\mu_n,P_\#\mu)\le D\,t_n^{1/p}\longrightarrow0.
$$

如果全部质量已匹配，则无需构造剩余耦合。由三角不等式，

$$
\limsup_n W_p(\mu_n,\mu)\le2(2^p+1)^{1/p}\epsilon.
$$

让 $\epsilon$ 任意小即得收敛。由 80.1 与本证明，$W_p$ 收敛等价于弱收敛加 $p$ 阶矩收敛，也等价于弱收敛加统一 $p$ 阶矩尾。

## 80.3 Cauchy 序列的紧性

设 $(\mu_n)$ 为 $W_p$-Cauchy 序列。我们直接证明其一致紧，而不假定闭有界集紧。固定 $0<\epsilon<1$，选 $\delta_k=2^{-k}$。对每个 $k\ge1$，选 $N_k$ 使所有 $n\ge N_k$ 满足 $W_p(\mu_n,\mu_{N_k})^p<\epsilon 2^{-k-2}\delta_k^p$。在 $\mu_{N_k}$ 下找紧集 $L_k$ 使 $\mu_{N_k}(L_k)>1-\epsilon 2^{-k-2}$。

对任一 $n\ge N_k$，用最优耦合连接到 $\mu_{N_k}$。若 $y\in L_k$ 且 $d(x,y)\le\delta_k$，则 $x$ 属于 $L_k$ 的闭 $\delta_k$ 邻域。由 Markov 不等式与并集界，$x$ 落在邻域外的概率少于 $\epsilon 2^{-k-1}$。对于 $n<N_k$ 的有限个测度，各取质量超过 $1-\epsilon 2^{-k-1}$ 的紧集，并与 $L_k$ 合并成紧集 $K_k$。这样

$$
\inf_n\mu_n(\{d(x,K_k)\le\delta_k\})\ge1-\epsilon 2^{-k-1}.
$$

令 $K=\bigcap_{k\ge1}\{d(x,K_k)\le\delta_k\}$。它闭，且由并集界 $\inf_n\mu_n(K)\ge1-\epsilon/2$。对任意覆盖半径 $\eta>0$，选 $k$ 使 $\delta_k<\eta/3$，再取 $K_k$ 的有限 $\eta/3$ 网；由于紧集上距离下确界达到，这些网点的 $\eta$ 球可覆盖 $K$。因而 $K$ 全有界；它作为完备空间的闭子集仍完备，故紧。于是每个 $\epsilon$ 对应同一个覆盖全序列主要质量的紧集。这就证明一致紧性。

## 80.4 Cauchy 序列的矩尾及极限

给定 $\epsilon>0$，选 $N$ 使 $W_p(\mu_n,\mu_N)\le\epsilon$ 对 $n\ge N$ 成立。在相应最优耦合中，$r(x)\le d(x,y)+r(y)$，故

$$
(r(x)-R)_+\le d(x,y)+(r(y)-R)_+.
$$

取 $L^p$ 范数并使用 Minkowski，得到

$$
\|(r-R)_+\|_{L^p(\mu_n)}
\le\epsilon+\|(r-R)_+\|_{L^p(\mu_N)},\qquad n\ge N.
$$

极限 $R\to\infty$ 时，$\mu_N$ 的尾范数趋零；对有限多个 $n<N$ 也如此。又 $r\mathbf1_{\{r>2R\}}\le2(r-R)_+$，所以统一 $p$ 阶矩尾成立（先令 $R\to\infty$，再让 $\epsilon\to0$）。

由 80.3 的一致紧性和 Prokhorov 定理，存在弱收敛子列，设弱极限为 $\mu$。统一矩尾与 80.1 给 $\mu\in\mathcal P_p(M)$；80.2 证明该子列实际按 $W_p$ 收敛。最后由原序列的 Cauchy 性和三角不等式，全序列按 $W_p$ 收敛到 $\mu$。故 $(\mathcal P_p(M),W_p)$ 完备。

完备性与稠密性可进一步合并为可分性：在可数稠密点集（加入 $o$）上取有限支撑且有理质量的所有概率测度，其集合可数。任意 $\mu$ 可先以紧集上的有限近似网及外部的 $p$ 阶矩小尾量化到这些稠密点（量化误差任意小），再将有限权重近似为非负有理数且和为一；后一步的运输距离由有限空间的全变差界控制。故这个可数集合稠密。综上，概率运输空间本身也是 Polish 空间。

## 80.5 习题

<div data-mb-exercise="ch80-ex01">

在弱收敛前提下证明 $p$ 阶矩收敛和统一矩尾等价；证明在统一矩尾下弱极限确实具有有限 $p$ 阶矩。

</div>

<div data-mb-exercise="ch80-ex02">

证明有限量化可选取边界为极限测度零集的单元，并获得 $(2^p+1)\epsilon^p$ 的量化成本控制。由有限点上的未匹配质量证明弱收敛加统一矩尾推出 $W_p$ 收敛。

</div>

<div data-mb-exercise="ch80-ex03">

证明 $W_p$-Cauchy 序列一致紧，尤其解释为什么多尺度闭邻域的交是紧集，即使单个闭邻域本身不紧。

</div>

<div data-mb-exercise="ch80-ex04">

证明 $W_p$-Cauchy 序列具有统一矩尾；结合上一题与收敛判据证明完备性。说明路径上使用的是距离矩而非距离矩的未开方平均。

</div>

<div data-mb-exercise="ch80-ex05">

证明 $\mathcal P_p(M)$ 可分。再对实线概率 $\mu_n=(1-n^{-\theta})\delta_0+n^{-\theta}\delta_n$（$\theta>0$）计算 $W_p(\mu_n,\delta_0)$，判断何时弱收敛但不按 $W_p$ 收敛。

</div>

[本章习题解答](SOLUTIONS.md#第八十章)
