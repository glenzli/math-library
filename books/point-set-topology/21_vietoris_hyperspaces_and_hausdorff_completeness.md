# 第二十一章　把一个紧集当作一个点，怎样定义它的邻域

用越来越密的有限点列画一条线段，单看其中某个点的极限，读不出整条线段。我们想让「一个紧集」成为某个新空间中的一个点：既要求候选集合大体没有跑出指定范围，又要求原集合的重要部分没有漏掉。前一要求看包含，后一要求看相交，合起来给出 Vietoris 拓扑。在有度量时，这两类要求可以合为一条对称的 Hausdorff 距离，再进一步问：一串紧集若彼此越来越近，极限会不会仍是一只非空紧集？

## 21.1　既不能跑出去，也不能不碰到指定位置

记 $\mathcal K(X)$ 为拓扑空间 $X$ 的所有**非空紧子集**。对 $X$ 的开集 $U$，定义两类基本测试：
$$
\square U=\{A\in\mathcal K(X):A\subset U\},\qquad
\lozenge U=\{A\in\mathcal K(X):A\cap U\ne\varnothing\}.
$$
它们作为子基生成的拓扑叫 **Vietoris 拓扑**。常用的基邻域另写成
$$
\langle U_1,\ldots,U_m\rangle
=\square\Bigl(\bigcup_{j=1}^m U_j\Bigr)
\cap\bigcap_{j=1}^m\lozenge U_j .
$$
它既要求整个紧集留在这些开集的并里，又要求每个 $U_j$ 至少碰到一点。一般的有限子基交 $\square U\cap\bigcap_j\lozenge V_j$ 可将 $V_j$ 改成 $U\cap V_j$，再把 $U$ 本身放进尖括号；因候选集非空，这不会多加条件。若没有包含条件，就取 $U=X$。所以这些尖括号的集合确实成一组基。

**命题 21.1。** 连续映射 $f:X\to Y$ 给出连续映射 $\mathcal K(f):\mathcal K(X)\to\mathcal K(Y)$，将 $A$ 送到 $f(A)$。

**证明。** 紧集的连续像非空且紧。候选像集包含于 $U$，等价于原集包含于 $f^{-1}(U)$；像集与 $U$ 相交，等价于原集与 $f^{-1}(U)$ 相交。于是两种子基的原像仍是同种开测试，连续性成立。$\square$

## 21.2　Hausdorff 距离把两种测试捆成一个数字

若 $X$ 带度量 $d$，令 $d(x,A)=\inf_{a\in A}d(x,a)$。对非空紧集定义
$$
h(A,B)=\max\left\{\sup_{a\in A}d(a,B),\,\sup_{b\in B}d(b,A)\right\}.
\tag{21.1}
$$
两个方向都要检查。例如 $A=\{0\}$、$B=\{0,1\}$ 时，第一个方向的误差是零，第二个是 $1$。紧集有界且闭，所以 $h$ 有限，$h(A,B)=0$ 迫使两个集相等。用 $d(a,C)\le d(a,b)+d(b,C)$，对 $b\in B$ 取下确界，再对 $a\in A$ 取上确界，得到 $A$ 到 $C$ 的单向误差至多 $h(A,B)+h(B,C)$；另一向相同。因此 $h$ 是度量。

**定理 21.2。** 在度量空间的非空紧子集上，Hausdorff 度量诱导的拓扑正是 Vietoris 拓扑。

**证明。** 设 $A\in\langle U_1,\ldots,U_m\rangle$。$A$ 紧且包含在开集 $U=\bigcup_jU_j$ 内，所以若 $X\setminus U$ 非空，$A$ 到它有正距离。对每个 $j$，再取 $a_j\in A\cap U_j$ 及以它为心、包含在 $U_j$ 中的小球。若 $h(A,B)$ 小于这些球半径，且小于前述到闭补集的距离，那么 $B$ 不会跑出 $U$，而每个 $a_j$ 附近也能找到 $B$ 的点，所以 $B$ 留在同一个 Vietoris 邻域。若闭补集为空，只需保留相交的条件。

反过来，给 $A$ 的一个半径 $\epsilon$ 的 Hausdorff 球。用有限个以 $a_j\in A$ 为心、半径 $\epsilon/3$ 的开球 $U_j$ 覆盖 $A$。若 $B\in\langle U_1,\ldots,U_m\rangle$，它的每个点距 $A$ 至多 $\epsilon/3$；而 $A$ 的每一点落在某个 $U_j$ 内，该球里也有一个 $B$ 的点，故反向的误差至多 $2\epsilon/3$。于是这个 Vietoris 邻域包含于给定 Hausdorff 球。$\square$

若 $f$ 还是 $L$-Lipschitz，式（21.1）的两个方向分别给 $h(f(A),f(B))\le Lh(A,B)$；这比命题 21.1 的连续性更强，但不能仅凭 $f$ 连续就得到这个界。关于一般集合空间的这些子基可参看 [Michael 的原文](https://doi.org/10.2307/1990864)。

## 21.3　集合的 Cauchy 列何时仍然收敛到紧集

**定理 21.3。** 对非空度量空间 $X$，$(\mathcal K(X),h)$ 完备恰当 $X$ 完备；$(\mathcal K(X),h)$ 紧恰当 $X$ 紧。

**证明。** 假设 $X$ 完备，且 $(A_n)$ 是 Hausdorff 度量下的 Cauchy 列。对给定 $\epsilon>0$，某个 $A_N$ 的 $\epsilon/3$ 邻域容下全部足够后面的 $A_n$。用 $A_N$ 的有限 $\epsilon/3$ 网，再加上前面有限个紧集的有限网，可把 $\bigcup_n A_n$ 用有限个 $\epsilon$ 球罩住。因此其闭包 $B$ 全有界而且完备，是紧集。取
$$
A=\bigcap_{m\ge1}\overline{\bigcup_{n\ge m}A_n}.
$$
这是 $B$ 中非空嵌套紧集的交，故非空紧。固定 $\epsilon$ 并让 $h(A_n,A_j)<\epsilon$ 对所有 $n,j\ge N$ 成立。若 $x\in A$，可用来自越来越靠后集合的点逼近它，所以 $d(x,A_n)\le\epsilon$。反过来，若 $y\in A_n$ 且 $n\ge N$，对每个 $j\ge N$ 选 $y_j\in A_j$ 使 $d(y,y_j)<\epsilon$；用 $B$ 的紧性在 $j\to\infty$ 时提取一个收敛子列，极限属于 $A$ 且距 $y$ 不超过 $\epsilon$。两向合起来得 $h(A_n,A)\le\epsilon$。由 $\epsilon$ 任意，完备性成立。

若 $X$ 紧，对每个 $\epsilon>0$ 任选一个有限 $\epsilon/2$ 网 $N_\epsilon$。任一 $A$ 可用 $N_\epsilon$ 中所有距 $A$ 小于 $\epsilon$ 的点组成的非空子集近似：这些点都靠近 $A$，且 $A$ 的每一点周围也有这样的网点，故 Hausdorff 距离至多 $\epsilon$。网的非空子集只有有限多个，所以 $\mathcal K(X)$ 全有界，结合刚证的完备性得紧。

反过来，映射 $x\mapsto\{x\}$ 是等距的，而且其像是闭的：若单点集在 Hausdorff 意义下趋向 $A$，则 $\operatorname{diam}(A)\le2h(A,\{x_n\})$，迫使 $A$ 仍是单点。故 $\mathcal K(X)$ 完备或紧，分别迫使其中的闭单点子空间完备或紧。$\square$

在这个新空间里，非空紧集本身成了能迭代的「状态」。下一章利用它的完备性，将若干收缩作用一同施加，求出稳定下来的整个集合，而不是单个不动点。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**21.1** 对实线上的闭区间 $A=[a,b]$、$B=[c,d]$，证明 $h(A,B)=\max\{|a-c|,|b-d|\}$，允许任一闭区间缩成一点。用这个公式解释，为什么只比较两个区间的长度不能代替 Hausdorff 距离。

</div>

<div data-mb-exercise="ch21-ex02">

**21.2** 在 $[0,1]$ 中取 $A_n=\{j/n:0\le j\le n\}$，求 $h(A_n,[0,1])$ 的精确值。若改取只留内部网点的 $B_n=\{j/n:1\le j\le n-1\}$（$n\ge2$），距离是多少？说明两列的 Vietoris 极限是否相同。

</div>

<div data-mb-exercise="ch21-ex03">

**21.3** 证明对非空紧集有 $h(A,B)=\sup_{x\in X}|d(x,A)-d(x,B)|$。再分别求同心半径为 $r,R$ 的两圆的 Hausdorff 距离，以及一只半径 $r$ 的圆与由它围成的闭圆盘的距离。

</div>

<div data-mb-exercise="ch21-ex04">

**21.4** 在 $\mathbb R$ 上取 $f(x)=x^2$。证明诱导的 $\mathcal K(f)$ 连续却不是一致连续。提示：比较 $\{n\}$ 与 $\{n+1/n\}$ 的原像与像集的距离。

</div>

<div data-mb-exercise="ch21-ex05">

**21.5** 设度量空间 $X$ 非空且连通。证明 $\mathcal K(X)$ 连通。可以先证明「至多含 $m$ 点的非空子集」是 $X^m$ 的连续像，再证明这些子空间的并在 $\mathcal K(X)$ 中稠密。

</div>
