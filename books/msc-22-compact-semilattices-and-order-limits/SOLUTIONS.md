# 习题解答

<div data-mb-solution="answer-semi-01-two-branches" data-mb-for="semi-01-two-branches">

**1.1。** $D$ 在水平轴上递增，第一坐标 $1-1/n$ 的上确界是 $1$，所以 $\sup D=(1,0)$。加入 $(0,1/2)$ 后，该点与 $D$ 中任意点 $(1-1/n,0)$ 都没有共同上界，因为共同上界要同时有两个正坐标。这排除了有向性及上确界。任何共同下界既要小于等于一个水平轴的点，也要小于等于 $(0,1/2)$，故两个坐标都只能为零。因此下确界是 $(0,0)$。

</div>

<div data-mb-solution="answer-semi-01-subsets-as-product" data-mb-for="semi-01-subsets-as-product">

**1.2。** 每个子集用其示性函数表示，交在任一坐标上是两个 $\{0,1\}$ 值取较小值。这个二元运算在离散拓扑下连续，所以交的所有坐标映射都连续，交本身在积拓扑下联合连续。对非空集合族 $\mathcal A$，若坐标 $i$ 属于所有成员，则各有限交在 $i$ 的值始终为 $1$。若某个成员 $B$ 不含 $i$，从含 $B$ 的有限组开始，$i$ 的值就一直为 $0$。这两个值恰是整个集合族交的相应坐标。

对按包含有向的集合族 $\mathcal D$，若 $i$ 属于其并，选含 $i$ 的一项 $B\in\mathcal D$，则其后的成员都含 $i$。若 $i$ 不在并里，任何成员都不含它。这两种逐坐标的最终行为给出拓扑收敛，因为积空间的基本开邻域只要求有限个坐标，而有向性允许把这些坐标的起始指标压到同一个后续指标。第一种网中也可以直接把各个见证成员并入同一个有限指标组。

</div>

<div data-mb-solution="answer-semi-01-discontinuous-step" data-mb-for="semi-01-discontinuous-step">

**1.3。** $\min(x,y)$ 大于零恰当且仅当 $x,y$ 都大于零，所以 $f(\min(x,y))=\min(f(x),f(y))$。当 $n\to\infty$，$1/n\to0$，但 $f(1/n)=1$ 恒成立，而 $f(0)=0$，故 $f$ 在 $0$ 处不连续。令 $A=\{1/n:n\geq1\}$，则 $\inf A=0$，$f(\inf A)=0$，而 $f(A)=\{1\}$ 的下确界为 $1$。

</div>

<div data-mb-solution="answer-semi-01-closed-subsemilattice" data-mb-for="semi-01-closed-subsemilattice">

**1.4。** 对非空 $A\subseteq S$，$A$ 的每个非空有限交在 $S$ 中。由定理 1.4，该网在 $L$ 中收敛到 $\inf_L A$。$S$ 闭，故极限属于 $S$，并且它在继承序中仍为最大下界。对非空有向 $D\subseteq S$，组成网的每个点都在 $S$。由定理 1.3，该网收敛到 $\sup_L D$，它也属于 $S$，且在继承序中为最小上界。

$(0,1]$ 在取较小值时封闭，但它不是 $[0,1]$ 的闭子集。序列 $\{1/n:n\geq1\}$ 的下确界是 $0$，落在子半格外。事实上该集合在 $(0,1]$ 中没有任何下界。

</div>

<div data-mb-solution="answer-semi-01-meet-but-not-join" data-mb-for="semi-01-meet-but-not-join">

**1.5。** 较小值函数连续，例如 $\min(x,y)=(x+y-|x-y|)/2$。若 $a=(x,y)$、$b=(u,v)$，则

$$
f(a\wedge b)=\min(\min(x,u),\min(y,v))
=\min(\min(x,y),\min(u,v))=f(a)\wedge f(b).
$$

但对 $a=(1,0), b=(0,1)$，它们的上确界是 $(1,1)$，其 $f$ 值为 $1$。$f(a)=f(b)=0$，在 $[0,1]$ 中的上确界却为 $0$。这里 $\{a,b\}$ 并非有向集，因为它自身不含二者的共同上界。

</div>
