# 第二十一章　把一个紧集当作一个点，怎样定义它的邻域

本章在非空紧子集所成的超空间上定义 Vietoris 拓扑，并证明连续映射诱导连续的超空间映射。对度量空间，引入 Hausdorff 距离，证明其诱导拓扑与 Vietoris 拓扑一致，进一步刻画超空间的完备性与紧致性。

## 21.1　既不能跑出去，也不能不碰到指定位置

记 $\mathcal K(X)$ 为拓扑空间 $X$ 的所有**非空紧子集**。对 $X$ 的开集 $U$，定义两类子基集合：
$$
\square U=\{A\in\mathcal K(X):A\subset U\},\qquad
\lozenge U=\{A\in\mathcal K(X):A\cap U\ne\varnothing\}.
$$
它们作为子基生成的拓扑称为 **Vietoris 拓扑**。对任意正整数 $m$ 及开集 $U_1,\ldots,U_m$，定义下列基开集：
$$
\langle U_1,\ldots,U_m\rangle
=\square\Bigl(\bigcup_{j=1}^m U_j\Bigr)
\cap\bigcap_{j=1}^m\lozenge U_j .
$$
该条件要求紧集包含于这些开集的并，并与每个 $U_j$ 相交。利用多个包含条件的交等于包含于相应开集之交，可将一般的有限子基交写为 $\square U\cap\bigcap_j\lozenge V_j$。对这一形式，将 $V_j$ 改成 $U\cap V_j$，再将 $U$ 作为一个基开集参数；由于紧集非空，此操作不增加额外条件。若没有包含条件，就取 $U=X$。所以上述形如尖括号的集合构成一组拓扑基。

**命题 21.1。** 连续映射 $f:X\to Y$ 给出连续映射 $\mathcal K(f):\mathcal K(X)\to\mathcal K(Y)$，将 $A$ 映至 $f(A)$。

**证明。** 紧集的连续像非空且紧。像集包含于 $U$，等价于原紧集包含于 $f^{-1}(U)$；像集与 $U$ 相交，等价于原紧集与 $f^{-1}(U)$ 相交。于是两类子基的原像均为相应类型的子基集合，故诱导映射连续。$\square$

## 21.2　Hausdorff 距离把两种测试捆成一个数字

若 $X$ 带度量 $d$，令 $d(x,A)=\inf_{a\in A}d(x,a)$。对非空紧集定义
$$
h(A,B)=\max\left\{\sup_{a\in A}d(a,B),\,\sup_{b\in B}d(b,A)\right\}.
\tag{21.1}
$$
Hausdorff 距离取两个方向的最大偏差。例如 $A=\{0\}$、$B=\{0,1\}$ 时，第一个单向距离是零，第二个单向距离为 $1$。紧集有界且闭，所以 $h$ 有限，且 $h(A,B)=0$ 蕴含 $A\subseteq B$ 与 $B\subseteq A$，从而两个集合相等。非负性、对称性由定义即得。利用 $d(a,C)\le d(a,b)+d(b,C)$，对 $b\in B$ 取下确界，再对 $a\in A$ 取上确界，得到 $A$ 到 $C$ 的单向距离不超过 $h(A,B)+h(B,C)$；反向同理。因此 $h$ 是度量。

**定理 21.2。** 在度量空间的非空紧子集上，Hausdorff 度量诱导的拓扑正是 Vietoris 拓扑。

**证明。** 设 $A\in\langle U_1,\ldots,U_m\rangle$。$A$ 紧且包含在开集 $U=\bigcup_jU_j$ 内，所以若 $X\setminus U$ 非空，则函数 $a\mapsto d(a,X\setminus U)$ 在 $A$ 上连续且严格正，故由紧致性在 $A$ 上的最小值严格为正。对每个 $j$，取 $a_j\in A\cap U_j$ 及以它为心、包含在 $U_j$ 中的开球。若 $h(A,B)$ 小于这些球半径，且小于前述到闭补集的距离，则 $B$ 包含于 $U$，而以每个 $a_j$ 为中心的小球均与 $B$ 相交，故 $B$ 属于同一 Vietoris 邻域。若闭补集为空，只须验证相交条件。

反过来，给定中心为 $A$、半径为 $\epsilon$ 的 Hausdorff 开球。用有限个以 $a_j\in A$ 为心、半径 $\epsilon/3$ 的开球 $U_j$ 覆盖 $A$。若 $B\in\langle U_1,\ldots,U_m\rangle$，其中每点到 $A$ 的距离至多 $\epsilon/3$；而 $A$ 的每一点落在某个 $U_j$ 内，该开球与 $B$ 相交，故反向距离不超过 $2\epsilon/3$。于是这个 Vietoris 邻域包含于给定 Hausdorff 球。$\square$

若 $f$ 还是 $L$-Lipschitz，式（21.1）的两个方向分别给 $h(f(A),f(B))\le Lh(A,B)$；该估计强于命题 21.1 的连续性结论，但不能仅凭 $f$ 连续就得到这个界。关于一般集合空间的这些子基可参看 [Michael 的原文](https://doi.org/10.2307/1990864)。

## 21.3　集合的 Cauchy 列何时仍然收敛到紧集

**定理 21.3。** 对非空度量空间 $X$，$(\mathcal K(X),h)$ 完备恰当 $X$ 完备；$(\mathcal K(X),h)$ 紧恰当 $X$ 紧。

**证明。** 假设 $X$ 完备，且 $(A_n)$ 是 Hausdorff 度量下的 Cauchy 列。对给定 $\epsilon>0$，存在某个 $A_N$，使其 $\epsilon/3$ 邻域包含此后全部 $A_n$。用 $A_N$ 的有限 $\epsilon/3$ 网，并取此前有限个紧集各自的有限网，可将 $\bigcup_n A_n$ 由有限个 $\epsilon$ 开球覆盖。因此其闭包 $B$ 仍全有界（将近似半径先取为目标半径的一半），而且作为完备空间的闭子集完备，故由第十一章的判据紧致。取
$$
A=\bigcap_{m\ge1}\overline{\bigcup_{n\ge m}A_n}.
$$
这是 $B$ 中非空嵌套紧集的交，故非空紧。固定 $\epsilon$ 并让 $h(A_n,A_j)<\epsilon$ 对所有 $n,j\ge N$ 成立。若 $x\in A$ 且 $n\ge N$，则对任意 $j\ge N$，$A_j$ 中所有点到 $A_n$ 的距离小于 $\epsilon$。由于到 $A_n$ 的距离函数连续，$\overline{\bigcup_{j\ge N}A_j}$ 中所有点到 $A_n$ 的距离至多 $\epsilon$，特别地 $d(x,A_n)\le\epsilon$。反过来，若 $y\in A_n$ 且 $n\ge N$，由可数选择对每个 $j\ge N$ 选 $y_j\in A_j$ 使 $d(y,y_j)<\epsilon$；由 $B$ 的紧性，对 $j\to\infty$ 的序列取收敛子列，极限属于 $A$ 且距 $y$ 不超过 $\epsilon$。合并两个方向的估计，得 $h(A_n,A)\le\epsilon$。由于 $\epsilon$ 任意，完备性成立。

若 $X$ 紧，给定 $\epsilon>0$，取一个有限 $\epsilon/4$ 网 $N_\epsilon$。任一 $A$ 可用 $N_\epsilon$ 中所有到 $A$ 的距离小于 $\epsilon/2$ 的点组成的非空子集来逼近：这些网点均在所给误差内接近 $A$，且 $A$ 的每点附近亦存在满足该误差条件的网点，故 Hausdorff 距离至多 $\epsilon/2<\epsilon$。有限网的非空子集组成有限族，所以 $\mathcal K(X)$ 全有界，结合已证完备性得紧致性。

反过来，映射 $x\mapsto\{x\}$ 是等距的，而且其像是闭的：若单点集在 Hausdorff 意义下趋向 $A$，则 $\operatorname{diam}(A)\le2h(A,\{x_n\})$，故 $A$ 为单点集。因此 $\mathcal K(X)$ 完备或紧，分别蕴含该闭子空间完备或紧。$\square$

下一章将利用非空紧子集空间的完备性，将有限个收缩映射诱导为该空间上的单一收缩算子，以研究不变紧集。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**21.1** 对实线上的闭区间 $A=[a,b]$、$B=[c,d]$，证明 $h(A,B)=\max\{|a-c|,|b-d|\}$，允许任一闭区间缩成一点。用这个公式解释，为什么只比较两个区间的长度不能代替 Hausdorff 距离。

</div>

<div data-mb-exercise="ch21-ex02">

**21.2** 在 $[0,1]$ 中取 $A_n=\{j/n:0\le j\le n\}$，求 $h(A_n,[0,1])$ 的精确值。若改取只留内部网点的 $B_n=\{j/n:1\le j\le n-1\}$（$n\ge2$），距离是多少？说明两列的 Vietoris 极限是否相同。

</div>

<div data-mb-exercise="ch21-ex03">

**21.3** 证明对非空紧集有 $h(A,B)=\sup_{x\in X}|d(x,A)-d(x,B)|$。再分别求同心半径为 $r,R$ 的两圆的 Hausdorff 距离，以及一个半径 $r$ 的圆与以它为边界的闭圆盘的距离。

</div>

<div data-mb-exercise="ch21-ex04">

**21.4** 在 $\mathbb R$ 上取 $f(x)=x^2$。证明诱导的 $\mathcal K(f)$ 连续却不是一致连续。提示：比较 $\{n\}$ 与 $\{n+1/n\}$ 的原像与像集的距离。

</div>

<div data-mb-exercise="ch21-ex05">

**21.5** 设度量空间 $X$ 非空且连通。证明 $\mathcal K(X)$ 连通。可以先证明「至多含 $m$ 点的非空子集」是 $X^m$ 的连续像，再证明这些子空间的并在 $\mathcal K(X)$ 中稠密。

</div>
