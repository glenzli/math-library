# 习题解答

## 第一章

<div data-mb-solution="den01-four-arm-orders-answer" data-mb-for="den01-four-arm-orders">

**解答 1.1。** 四条闭线段在原点 $o$ 相交，故并集紧且道路连通。原点的小球交由仍在原点相接的四个小段组成，非零点的小球可只遇自己的枝，所以空间局部连通。去掉 $o$ 后四根半开枝相互分开。一个避开 $o$ 的圈只能在一根枝中。一个经过 $o$ 的圈删掉该点后仍连通，也只能在一根枝中，取闭包仍在闭线段里。两个情形都不可能，所以 $X$ 是树枝状连续统。

所求弧是 $[0,1/2]\times\{0\}$ 与 $\{0\}\times[-1/2,0]$ 的并。删掉 $o$ 后有四个分支。删掉 $(1/2,0)$ 时，外段 $(1/2,1]\times\{0\}$ 与含原点的其余部分分开，共两个分支。删掉 $(1,0)$ 时，剩余的右枝还能通过原点与其他三枝连接，故只剩一个分支。

</div>

<div data-mb-solution="den01-three-convex-sets-answer" data-mb-for="den01-three-convex-sets">

**解答 1.2。** 取 $u\in A_1\cap A_2$、$v\in A_2\cap A_3$、$w\in A_3\cap A_1$。由推论 1.5 的弧凸性，$[u,w]\subseteq A_1$、$[u,v]\subseteq A_2$、$[v,w]\subseteq A_3$。命题 1.6 给出三条弧的公共点 $m$，它就属于三个集合的交。若取到的某些点相同，命题仍适用，退化弧按单点处理。

</div>

<div data-mb-solution="den01-subcontinuum-local-connectedness-answer" data-mb-for="den01-subcontinuum-local-connectedness">

**解答 1.3。** $A$ 非空、闭且连通，因 $D$ 紧而为连续统。它也不含简单闭曲线，因为任何这样的曲线也会出现在 $D$ 里。给定 $x\in A$ 及其相对开邻域 $O$，取 $D$ 中开集 $V$ 使 $O=V\cap A$，再在 $V$ 中选含 $x$ 的连通开集 $W$。由推论 1.5，$W$ 和 $A$ 都弧凸，故交集 $W\cap A$ 弧凸并含 $x$，因此连通。它是 $A$ 中包含于 $O$ 的开邻域，故 $A$ 局部连通，符合树枝状连续统的定义。

</div>

<div data-mb-solution="den01-circle-boundary-answer" data-mb-for="den01-circle-boundary">

**解答 1.4。** 设两个点为 $x,y$。$S^1\setminus\{x,y\}$ 是两段相互分离的开弧，每段闭包都连接 $x,y$。任何连接 $x,y$ 的弧的内部同胚于开区间，是避开两端的连通集，因此只在其中一段内。整条弧作为该段闭包的连通子集，含两端，只能是整个闭包。故恰有两条弧。删去圆上任一点后，余集同胚于开区间，仍连通。取 $z$ 位于上述其中一条弧的内部，则这条弧经过 $z$，但两端在删去 $z$ 后仍同分支。因而圆既失去弧的唯一性，也失去通过一条指定弧的内部点判分支的结论。

</div>

<div data-mb-solution="den01-component-closure-answer" data-mb-for="den01-component-closure">

**解答 1.5。** 连通集的闭包连通，所以 $U$ 的闭包在子空间 $D\setminus\{z\}$ 中仍连通，再由分支的极大性知它就是 $U$。故在 $D$ 中只能添上 $z$。任取 $x\in U$，弧 $[x,z]\setminus\{z\}$ 是含 $x$ 的补集连通子集，因而包含于 $U$。沿该弧趋向端点可知 $z\in\overline U^{\,D}$，于是等式成立。不同分支互不相交，所以它们的闭包恰交于 $\{z\}$。

</div>

## 第二章

<div data-mb-solution="den02-first-point-on-a-tripod-answer" data-mb-for="den02-first-point-on-a-tripod">

**解答 2.1。** 对横轴上的 $-1\le t\le1$，以及纵轴上的 $0\le t\le1$，分别有

$$
 r_A(t,0)=(\max\{-1/2,\min\{t,0\}\},0),\qquad
 r_A(0,t)=(0,\min\{t,1/2\}).
$$

横轴左侧超出 $-1/2$ 的部分、横轴正侧及纵轴高于 $1/2$ 的部分是补集的三个分支。沿这些枝向 $A$ 走，首点依次为 $(-1/2,0)$、$(0,0)$ 与 $(0,1/2)$，所以公式在三个分支上取相应常值，在 $A$ 内为恒等。

</div>

<div data-mb-solution="den02-nested-retractions-answer" data-mb-for="den02-nested-retractions">

**解答 2.2。** 取任意 $x\in D$ 和 $a\in A$。弧 $[x,a]$ 第一次进入 $B$ 的点是 $b=r_B(x)$，因为 $a\in B$。在 $b$ 前面的点都不在 $B$，所以也不在 $A$。从 $b$ 到 $a$ 的末尾子弧上的 $A$ 首点正是 $r_A(b)$。因此整条 $[x,a]$ 的 $A$ 首点为 $r_A(r_B(x))$，由唯一性等于 $r_A(x)$。这也包括 $x$ 已在 $B$ 或 $A$ 中的情形。

</div>

<div data-mb-solution="den02-truncated-short-spokes-answer" data-mb-for="den02-truncated-short-spokes">

**解答 2.3。** 在保留的第 $j$ 根枝（$j\le n$）上，点 $t v_j$ 沿本枝遇到的首点是

$$
 r_T(t v_j)=\min\!\left\{t,\frac{n}{(n+1)j}\right\}v_j.
$$

在未保留的枝（$j>n$）上，去 $T$ 的弧先到原点，所以回缩值是 $0$。保留枝的移动距离至多 $1/((n+1)j)$，最大为 $1/(n+1)$，可在第一枝端点取到。未保留枝的最大原点距离同样为 $1/(n+1)$，在第 $n+1$ 根枝的端点取到。因此全局最大距离为 $1/(n+1)$。

</div>

<div data-mb-solution="den02-inverse-limit-of-finite-trees-answer" data-mb-for="den02-inverse-limit-of-finite-trees">

**解答 2.4。** 对 $m\le n$，用 2.2 得 $r_{T_m}\circ r_{T_n}=r_{T_m}$。所以给出的坐标列满足连接条件，并由各坐标的连续性给出到逆极限的连续映射。若两点的所有像坐标相同，定理 2.2 使各自的首点列分别趋向原来的点，由极限唯一性知两点相同。

反过来，对兼容列 $(y_n)_n$，将 $y_n\in T_n$ 看成 $D$ 的点。紧度量空间的序列紧性给出子列 $y_{n_j}\to y\in D$。固定 $m$，当 $n_j\ge m$ 时，由连接条件及嵌套回缩的复合公式有 $r_{T_m}(y_{n_j})=y_m$。连续性给 $r_{T_m}(y)=y_m$，对任意 $m$ 都成立。所以每个兼容列都有原像，映射为连续双射。目标是 Hausdorff 的乘积子空间，定义域紧，故该映射为同胚。

</div>

<div data-mb-solution="den02-comb-failure-answer" data-mb-for="den02-comb-failure">

**解答 2.5。** 连接 $p$ 与 $a$ 的弧是零号齿上的竖段，$z$ 在其内部。然而保留底线与所有横坐标为 $1/j$ 的竖齿，所得子集是连通的，因为每个竖齿都接到底线。该子集在 $K\setminus\{z\}$ 中稠密，零号齿上的每个剩余点都能用相同高度的竖齿点逼近。因此 $K\setminus\{z\}$ 是连通集的闭包，仍连通。

对 $p_j=(1/j,1/2)$，去 $A$ 的弧必须沿该齿下到底线，再沿底线走到 $a=(0,0)$，所以首点一直是 $a$。但 $p_j\to p$，且 $p\in A$ 的首点为 $p\ne a$。首点映射在 $p$ 不连续，这与定理 2.1 的局部连通前提相符。

</div>
