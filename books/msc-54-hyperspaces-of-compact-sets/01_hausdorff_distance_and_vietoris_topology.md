# 两个紧集之间怎样测距离

把区间 $[0,1]$ 平分成许多小段，只保留所有分点。当分段越来越细时，每个区间点都靠近一个分点。我们希望用同一个距离表达这种逼近，同时排除另一种现象。若在分点之外始终保留一个很远的点，虽然原区间仍被采样得很好，整个新集合却没有靠近区间。要比较两个集合，必须两个方向都检查。

## 用两个方向定义距离

设 $(X,d)$ 是非空度量空间。记 $\mathcal K(X)$ 为它的所有非空紧子集。对任意非空子集 $A\subseteq X$ 和 $x\in X$，定义点到集合的距离为 $d(x,A)=\inf_{a\in A}d(x,a)$。当 $A$ 紧致时，下确界在 $A$ 中取到。距离函数关于 $x$ 为 $1$-Lipschitz。事实上，对任意 $a\in A$，$d(x,a)\le d(x,y)+d(y,a)$，取下确界便得 $d(x,A)\le d(x,y)+d(y,A)$，交换 $x,y$ 得反向不等式。

**定义 1.1（Hausdorff 距离）。** 对 $A,B\in\mathcal K(X)$，记

$$
 e(A,B)=\max_{a\in A}d(a,B),\qquad
 d_H(A,B)=\max\{e(A,B),e(B,A)\}.
$$

这里的最大值存在，因为点到集合距离连续，且在紧集上取最大值。$e(A,B)$ 只规定 $A$ 中每点接近 $B$。例如若 $A\subset B$，它恒为零，$e(B,A)$ 则还会检测 $B$ 的额外点。我们始终在同一个环境空间 $(X,d)$ 中比较集合。

**命题 1.2（距离函数的统一公式）。** 对任意 $A,B\in\mathcal K(X)$，有

$$
 d_H(A,B)=\sup_{x\in X}|d(x,A)-d(x,B)|.
$$

由此 $d_H$ 是 $\mathcal K(X)$ 上的度量。

**证明。** 对任意 $x$，取 $a\in A$ 使 $d(x,a)=d(x,A)$，再取 $b\in B$ 使 $d(a,b)=d(a,B)$。则
$d(x,B)\le d(x,b)\le d(x,A)+e(A,B)$。交换 $A,B$ 可得 $d(x,A)\le d(x,B)+e(B,A)$。所以右边的上确界至多为 $d_H(A,B)$。当 $x$ 在 $A$ 中时，右侧的绝对值就是 $d(x,B)$，因此上确界至少为 $e(A,B)$。用 $x\in B$ 同样得到另一个下界，等式成立。

于是对三个集合，逐点应用实数三角不等式后取上确界，就得到 $d_H$ 的三角不等式。若 $d_H(A,B)=0$，两个距离函数相同。紧集在度量空间中闭，并且 $d(x,A)$ 的零集恰为 $A$，故 $A=B$。对称性和 $d_H(A,A)=0$ 直接从定义得到。$\square$

特别地，$x\mapsto\{x\}$ 是从 $X$ 到 $(\mathcal K(X),d_H)$ 的等距嵌入。集合逼近也可以比逐点配对更灵活。例如若 $A_n=\{0,1/n,\ldots,1\}$，它是区间 $[0,1]$ 的子集，而每个区间点最多离最近的分点 $1/(2n)$。因此 $d_H(A_n,[0,1])=1/(2n)$，集合极限可以包含比每个逼近集合更多的点。

## 从开集看出同一个拓扑

还有一种不写距离数值的办法。我们可以要求一个集合整个落在指定开集里，也可以要求它在指定开集里至少出现一点。这两类要求都需要保留。

**定义 1.3（Vietoris 拓扑）。** 对 $X$ 的开集 $U$，令

$$
 U^+=\{K\in\mathcal K(X):K\subset U\},\qquad
 U^-=\{K\in\mathcal K(X):K\cap U\ne\varnothing\}.
$$

以所有这样的 $U^+,U^-$ 为子基生成的拓扑称为 Vietoris 拓扑。上型条件是不要越出开集，下型条件是在开集里碰到一点。基本邻域由有限项取交形成。

**定理 1.4（拓扑等价）。** 对任意度量空间 $X$，$\mathcal K(X)$ 上的 Vietoris 拓扑就是 $d_H$ 的度量拓扑。

**证明。** 先证每种子基集合在度量下都开。若 $A\in U^+$ 且 $U\ne X$，则 $A$ 到闭集 $X\setminus U$ 的距离有正下界。因为对每个 $a\in A$，$d(a,X\setminus U)>0$，这个点到闭集的距离函数连续，故在紧集 $A$ 上取得一个正的最小值。若 $B$ 在充分小的 Hausdorff 球中，则 $B$ 中每点离 $A$ 的距离小于此下界，所以仍在 $U$。当 $U=X$ 时，$U^+$ 就是全空间。若 $A\in U^-$，选 $a\in A\cap U$ 和半径 $r>0$ 使 $B_d(a,r)\subset U$。当 $d_H(A,B)<r$ 时，$B$ 中有一点离 $a$ 小于 $r$，从而 $B\in U^-$。

再给定 $A\in\mathcal K(X)$ 和 $\varepsilon>0$，取有限多个 $a_i\in A$，使半径 $\varepsilon/3$ 的球 $B_d(a_i,\varepsilon/3)$ 覆盖 $A$。令 $U=\{x:d(x,A)<\varepsilon/2\}$。取 Vietoris 邻域

$$
 U^+\ \cap\ \bigcap_i B_d(a_i,\varepsilon/3)^- .
$$

它含 $A$。其中任一 $B$ 的各点离 $A$ 小于 $\varepsilon/2$，故 $e(B,A)\le\varepsilon/2$。对 $A$ 中任一点 $a$，选包含 $a$ 的一个 $a_i$ 的球，再从该球里选一个 $B$ 的点，得到 $d(a,B)<2\varepsilon/3$，所以 $e(A,B)\le2\varepsilon/3$。因此整个邻域落在以 $A$ 为中心、半径 $\varepsilon$ 的 Hausdorff 球内。两种拓扑相同。$\square$

例如在实线上，$B_n=\{0,n\}$ 总碰到任何含 $0$ 的开区间，但它并不趋于 $\{0\}$，因为远点从不进入 $\{0\}$ 周围的固定小区间。反过来，恒定的 $\{0\}$ 永远包含在任何含 $\{0,1\}$ 的开集内，但它无法接近 $1$ 处的下型条件。

**延伸阅读。** Michael 的论文将用有限多个开集描述的拓扑称为 finite topology。定义和基的构造可见 §1–2。本章证明了它在非空紧子集族上的度量形式。[Michael，*Topologies on Spaces of Subsets*，1951](https://doi.org/10.1090/S0002-9947-1951-0042109-4)

## 练习

<div data-mb-exercise="hcs01-singleton">

**1.1。** 在实线上取 $A=\{2\}$、$B=\{7\}$。分别由两向距离和距离函数公式算出 $d_H(A,B)$，并找一个使函数差的绝对值等于该距离的点。

</div>

<div data-mb-exercise="hcs01-two-directions">

**1.2。** 在实线上取 $A=\{0,2\}$、$B=\{1,4\}$。依次算 $e(A,B)$、$e(B,A)$ 和 $d_H(A,B)$，指出哪个点实现较大的误差。

</div>

<div data-mb-exercise="hcs01-interval-grid">

**1.3。** 对整数 $n\ge1$，在实线上取 $A_n=\{k/n:0\le k\le n,\ k\in\mathbb Z\}$。不用极限定理，直接证明 $d_H(A_n,[0,1])=1/(2n)$，并指出误差取到最大值的点。

</div>

<div data-mb-exercise="hcs01-upper-lower-separate">

**1.4。** 用 $B_n=\{0,n\}$ 对 $\{0\}$ 和恒定序列 $C_n=\{0\}$ 对 $\{0,1\}$，分别说明仅考虑下型邻域或仅考虑上型邻域会漏掉什么。算出这两组 Hausdorff 距离。

</div>

<div data-mb-exercise="hcs01-union-lipschitz">

**1.5。** 对 $A,A',B,B'\in\mathcal K(X)$，证明
$d_H(A\cup B,A'\cup B')\le\max\{d_H(A,A'),d_H(B,B')\}$。可用 $d(x,A\cup B)=\min\{d(x,A),d(x,B)\}$。

</div>
