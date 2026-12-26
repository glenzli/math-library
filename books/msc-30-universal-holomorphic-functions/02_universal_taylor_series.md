# 第二章　Taylor 部分和到了圆盘外还能做什么

单位圆盘内的全纯函数有一列确定的 Taylor 多项式。只要观察点始终在圆盘内部，部分和会逐渐显示原函数。把同一列多项式拿到圆盘外，其中一些部分和可能逼近一份指定目标，另一些部分和则逼近另一份目标。为了同时允许所有圆盘外的适当紧集，我们先用可数多个紧集收纳它们，再用一次多项式逼近连接圆盘内的原有数据与圆盘外的目标。

## 2.1 圆盘外的试验区域

沿用[第一章](01_universal_entire_translations.md)的 $\mathbb D$、$H(\mathbb D)$ 及紧开拓扑。对 $f\in H(\mathbb D)$，写 $a_k(f)=f^{(k)}(0)/k!$，把第 $n$ 个 Taylor 部分和定义为整个复平面上的多项式

$$
S_n(f)(z)=\sum_{k=0}^n a_k(f)z^k\qquad(n\ge0).
$$

对任意非空紧集 $K\subset\mathbb C$，记 $A(K)$ 为在 $K$ 上连续且在其内部全纯的复值函数。若 $K$ 的内部为空，后一个条件为空。圆盘外的目标紧集还要满足 $K\subset\mathbb C\setminus\mathbb D$ 和 $\mathbb C\setminus K$ 连通。横跨整条单位圆周时会出现绕行的障碍。例如 $K=\{|z|=1\}$、$g(z)=1/z$，对任意多项式 $p$，沿圆周逆时针有

$$
2\pi=\left|\int_{|z|=1}(g(z)-p(z))\,dz\right|
\le 2\pi\|g-p\|_K.
$$

因此这一目标与每个多项式的距离至少为一。圆盘外紧集的补集连通性正是下面逼近定理的条件。

**外部输入（Mergelyan 多项式逼近定理）。** 若 $L\subset\mathbb C$ 是非空紧集且 $\mathbb C\setminus L$ 连通，那么对任意 $u\in A(L)$ 和 $\varepsilon>0$，存在复系数多项式 $P$ 使 $\|P-u\|_L<\varepsilon$。这项定理用于逼近圆盘外的目标，也用于在圆盘内外的两个紧集上同时逼近。[Mergelyan，《复变量函数的一致逼近》，1952](https://www.mathnet.ru/php/archive.phtml?jrnid=rm&option_lang=eng&paperid=8302&wshow=paper)

## 2.2 把圆盘外的紧集放进一个可数族

**引理 2.1（可数的外部紧集族）。** 存在可数族 $(K_j)_{j\ge1}$，每个 $K_j$ 是 $\mathbb C\setminus\mathbb D$ 内非空、补集连通的紧集。每个符合相同条件的紧集 $K$ 都包含在某个 $K_j$ 中。

**证明。** 取整数 $N\ge2$ 和一组有限个圆心为有理复数、半径为正有理数的开圆盘。设它们的并 $V$ 连通，且同时与 $\mathbb D$ 和 $\{|z|>N\}$ 相交。考虑

$$
K_{N,V}=\{z:1\le |z|\le N\}\setminus V.
$$

舍去空集，所有这样的 $K_{N,V}$ 构成可数族。每一项紧且在单位盘外。它的补集是 $\mathbb D\cup V\cup\{|z|>N\}$，由 $V$ 把两个开区域连接起来，故连通。

现在给定目标紧集 $K$，选 $N>\max_{z\in K}|z|$。连通的开集 $\mathbb C\setminus K$ 中可用折线路径把 $0$ 和任一点 $|z|>N$ 连起来。确实，从 $0$ 可用这种路径到达的点在该开集中既开又闭，因为每点附近的小圆盘都允许补上直线段。所选路径的像是与 $K$ 不交的紧集，故与 $K$ 有正距离。用与 $K$ 不交的有理开圆盘覆盖该路径，每个盘都可选成与路径相交。取有限子覆盖，并记其并为 $V$。因 $V$ 中各盘均与其中的连通路径相交，$V$ 连通，也满足前一段的两项交叠要求。这个 $V$ 避开 $K$，所以 $K\subseteq K_{N,V}$。$\square$

还需要把圆盘内的观察区与 $K_j$ 合起来使用 Mergelyan。固定 $0<r<1$，记 $L=\overline D_r\cup K_j$。给定 $z\in\mathbb C\setminus L$，在 $r$ 和 $1$ 之间选一个半径 $s$。若 $|z|<s$，可先沿径向移到 $|z|=s$，始终留在 $r<|z|<1$ 的区域内，终点允许满足 $|z|=s$。再在开连通集 $\mathbb C\setminus K_j$ 中找一条路径通往同一个足够远的点。若这条路径进入 $|z|\le s$，可在它第一次及最后一次到达该闭盘的时刻之间，改走 $|z|=s$ 圆周上的一段弧。弧在 $K_j$ 之外，也避开 $\overline D_r$。由此每个 $z$ 都能在 $\mathbb C\setminus L$ 中连到同一个远点，故该补集连通。

## 2.3 用 Baire 定理选同一个 Taylor 级数

先看固定次数的映射。对 $r\in(0,1)$，Cauchy 系数估计给出

$$
|a_k(f)-a_k(g)|\le r^{-k}\|f-g\|_{\overline D_r}.
$$

若在固定外部紧集 $K_j$ 上观察 $S_n$，这条估计乘以 $\sup_{z\in K_j}|z|^k$ 后对 $0\le k\le n$ 求和，证明 $S_n:H(\mathbb D)\to C(K_j)$ 的限制映射连续。于是每一项有限次数的误差要求给出开集。

**定理 2.2（单位盘上的万有 Taylor 级数）。** 在 $H(\mathbb D)$ 中，具有以下性质的函数组成稠密 $G_\delta$ 集。对每个非空紧集 $K\subset\mathbb C\setminus\mathbb D$ 且 $\mathbb C\setminus K$ 连通、每个 $g\in A(K)$，存在严格递增的非负整数列 $n_\ell$ 使 $S_{n_\ell}(f)\to g$ 在 $K$ 上一致收敛。

**证明。** 给定引理 2.1 的 $K_j$、有理复系数多项式 $q$、正整数 $m,N$，置

$$
W(j,q,m,N)=\bigcup_{n\ge N}\left\{f\in H(\mathbb D):\|S_n(f)-q\|_{K_j}<1/m\right\}.
$$

每个 $W(j,q,m,N)$ 开，因为各个有限次数的映射连续。为证稠密，给定 $f_0$ 的基本邻域 $\|f-f_0\|_{\overline D_r}<\varepsilon$，其中 $0<r<1$。在 $L=\overline D_r\cup K_j$ 上定义 $u$，在 $\overline D_r$ 上令 $u=f_0$，在 $K_j$ 上令 $u=q$。这两个区域距离为正，故 $u$ 连续且在 $L$ 的内部全纯。前一节已证明 $L$ 的补集连通。Mergelyan 定理给出一个多项式 $P$，在 $L$ 上的误差小于 $\min\{\varepsilon,1/m\}$。取 $n\ge N$ 且大于 $P$ 的次数，则 $S_n(P)=P$，因此 $P$ 同时属于基本邻域和 $W(j,q,m,N)$。

用第一章的完备度量和 Baire 引理，所有 $W(j,q,m,N)$ 的交是稠密 $G_\delta$。若 $f$ 属于这个交，取所给 $K$ 并选择包含它的 $K_j$。由 Mergelyan 定理和有限个系数的有理近似，可对每个 $\ell\ge1$ 选有理复系数多项式 $q_\ell$ 使 $\|q_\ell-g\|_K<1/\ell$。注意 $q_\ell$ 作为多项式在整个 $K_j$ 都有定义。依次用 $N>n_{\ell-1}$ 的条件选 $n_\ell$，使 $\|S_{n_\ell}(f)-q_\ell\|_{K_j}<1/\ell$。在 $K$ 上，三角不等式给出 $\|S_{n_\ell}(f)-g\|_K<2/\ell$，得到一致逼近。

反过来，若 $f$ 有定理中的性质，直接令 $K=K_j$、$g=q|_{K_j}$，所得子列的指标趋于无穷，故可进入每个 $W(j,q,m,N)$。这证明具有性质的全体恰是该交集。$\square$

例如，取 $K=\{1,2\}$。其补集连通，因为平面中的折线路径可用小弧避开有限个点。对万有函数 $f$，可令同一子列的值 $S_{n_\ell}(f)(1)\to0$ 和 $S_{n_\ell}(f)(2)\to1$。这些部分和在每个 $\overline D_r$（$0<r<1$）上仍一致趋于 $f$，因为原 Taylor 展开在单位盘内局部一致收敛。两个区域上的极限由不同的条件确定，可以在同一子列上同时读取。

## 习题

<div data-mb-exercise="universal-02-rational-corridor">

**2.1　给定一个外部盘，找到可数族中的容器。** 设 $K=\{z:|z+2|\le1/4\}$。按引理 2.1 的构造，选 $N=3$ 和一张具有有理圆心、有理半径的开圆盘 $V$，使 $K\subseteq K_{N,V}$。说明 $\mathbb C\setminus K_{N,V}$ 连通。

</div>

<div data-mb-exercise="universal-02-taylor-continuity-bound">

**2.2　外部有限阶误差。** 对 $f,g\in H(\mathbb D)$，用半径 $1/2$ 的 Cauchy 估计求一个显式常数 $C_n$，使 $\|S_n(f)-S_n(g)\|_{\overline D_2}\le C_n\|f-g\|_{\overline D_{1/2}}$。

</div>

<div data-mb-exercise="universal-02-three-samples">

**2.3　同一个子列读出三个外部数值。** 取 $K=\{1,2,i\}$。对任意具有定理 2.2 性质的 $f$，说明为什么存在同一子列，使三个点的极限值依次为 $0,1,2$，且在 $\overline D_{1/2}$ 上仍一致趋于 $f$。写出一个对应的插值目标多项式。

</div>

<div data-mb-exercise="universal-02-radius-one">

**2.4　收敛半径为何恰为一。** 证明具有定理 2.2 性质的函数，其以零为中心的 Taylor 级数收敛半径恰为 $1$。若半径超过一，可以先观察一个位于单位盘外且位于收敛圆内的点。

</div>

<div data-mb-exercise="universal-02-polynomial-perturbation">

**2.5　加上一份固定多项式。** 设 $p$ 为任意复系数多项式。证明 $f$ 具有定理 2.2 的性质当且仅当 $f+p$ 具有这一性质。

</div>
