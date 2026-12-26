# 从一列紧集里挑出一个极限

如果环境空间紧致，我们可以用有限个小球盖住它。一个紧子集要逼近到给定精度，只需记录哪些球离它够近，于是暂时只剩有限种记录。不断提高精度就能选出一列越来越彼此接近的紧集。还要确认这样选出的 Cauchy 列真的会落到某个非空紧集上。第一章的距离函数公式给出一个可以直接检查的候选。

## 从 Cauchy 列恢复零集

以下设 $(X,d)$ 为非空紧度量空间。使用紧度量空间与序列紧致的等价这一先修。对 $A\in\mathcal K(X)$ 写 $f_A(x)=d(x,A)$。

**命题 2.1（Cauchy 列的极限）。** 若 $(A_n)$ 在 $d_H$ 下为 Cauchy 列，则 $f_{A_n}$ 一致收敛到连续函数 $f:X\to[0,\infty)$，且 $A=f^{-1}(0)$ 为非空紧集。还有 $d_H(A_n,A)\to0$。

**证明。** 由命题 1.2，$f_{A_n}$ 是关于一致范数的 Cauchy 列。对每个 $x$，实数列 $f_{A_n}(x)$ 有极限 $f(x)$。在 Cauchy 不等式中固定 $n$、让第二个指标趋于无穷，得 $\sup_x|f_{A_n}(x)-f(x)|\to0$。所以极限连续且非负。取任意 $a_n\in A_n$，由紧致性在其中抽出 $a_{n_j}\to a\in X$。因为 $f_{A_{n_j}}(a_{n_j})=0$，一致收敛给 $f(a_{n_j})\to0$。连续性给 $f(a)=0$，因此 $A$ 非空，作为紧空间中的闭集也紧致。

对 $a\in A$，有
$d(a,A_n)=|f_{A_n}(a)-f(a)|\le\|f_{A_n}-f\|_\infty$，所以 $e(A,A_n)\to0$。若另一个方向不趋于零，则有 $\varepsilon>0$ 及一个子列 $A_{n_j}$，可以选 $b_j\in A_{n_j}$ 满足 $d(b_j,A)\ge\varepsilon$。由紧致性再次取子列使 $b_j\to b$。同理，由 $f_{A_{n_j}}(b_j)=0$ 和一致收敛可得 $f(b)=0$，故 $b\in A$。于是 $d(b_j,A)\le d(b_j,b)\to0$，与所选下界矛盾。两向距离均趋零。$\square$

特别地，对这个极限集又应用命题 1.2，可知上面的函数 $f$ 就是 $d(\,\cdot\,,A)$。零集不只是一个候选，它确定了整列紧集的唯一极限。

## 有限网给出所需的 Cauchy 子列

**定理 2.2（Blaschke 选择定理）。** 若 $X$ 为非空紧度量空间，则 $(\mathcal K(X),d_H)$ 紧致。具体地，每一列非空紧子集都有一个收敛到非空紧集的子列。

**证明。** 对每个 $\delta>0$，用紧致性选有限集 $F\subset X$，使以 $F$ 中各点为中心、半径 $\delta$ 的球覆盖 $X$。对任意 $A$，取

$$
 F_A=\{x\in F:d(x,A)<\delta\}.
$$

每个 $a\in A$ 都落在某个网点的球里，那个网点便属于 $F_A$。所以 $F_A$ 非空，$e(A,F_A)\le\delta$。反向距离也至多 $\delta$，因为每个 $F_A$ 的点离 $A$ 小于 $\delta$。于是每个 $A$ 都离 $F$ 的某个非空子集不超过 $\delta$。而 $F$ 的非空子集只有有限个，因此有限多个半径 $2\delta$ 的 Hausdorff 球就够覆盖 $\mathcal K(X)$。

现取任意序列 $(A_n)$。先在一组半径 $2^{-1}$ 的有限覆盖球中选一个包含无穷多项的球，保留对应的指标。对所保留的指标在半径 $2^{-2}$ 的有限覆盖中重复操作，逐步得到嵌套的无穷指标集。第 $j$ 步取一个比上一步更大的保留指标 $n_j$。若 $i,j\ge k$，两个 $A_{n_i},A_{n_j}$ 都处在第 $k$ 步的那个球里，因此相距至多 $2^{1-k}$。这证明对角子列为 Cauchy 列。由命题 2.1，它收敛到 $\mathcal K(X)$ 中的一点。所得度量空间序列紧致，因此紧致。$\square$

这个证明把两个作用分开。有限网负责从任意序列选出 Cauchy 子列，距离函数负责恢复该子列的极限。可以对照 Petrunin 讲义中用有限 $\varepsilon$-网解释选择结论的第 4.8 条。[Petrunin，*Lectures in Metric Geometry*，定理 4.8](https://anton-petrunin.github.io/metric-geometry/tex/lectures.pdf#page=49)

## 嵌套的极限与交集的区别

**命题 2.3（递减的紧集）。** 在任意度量空间中，设 $A_1\supseteq A_2\supseteq\cdots$ 都是非空紧集。则 $A=\bigcap_{n\ge1}A_n$ 非空紧致，且 $d_H(A_n,A)\to0$。

**证明。** 每个 $A_n$ 都是 $A_1$ 中非空闭集，任何有限交等于其中最内的一集。由 $A_1$ 的紧致性，交集非空，且为闭子集所以紧。因为 $A\subset A_n$，有 $e(A,A_n)=0$。若 $e(A_n,A)$ 不趋零，可取 $\varepsilon>0$、一列递增指标 $n_j$ 和 $x_j\in A_{n_j}$，使 $d(x_j,A)\ge\varepsilon$。由于 $x_j\in A_1$，再抽子列使 $x_j\to x$。固定任意 $m$，从某一项起 $n_j\ge m$，所以这些 $x_j$ 都在闭集 $A_m$ 中。这迫使 $x\in A_m$ 对所有 $m$ 成立，故 $x\in A$。于是 $d(x_j,A)\le d(x_j,x)\to0$，矛盾。$\square$

递减情形中可以用交集直接找极限。一般情况下，两列集合各自收敛，并不保证它们的逐项交集收敛到极限的交。比如在 $[0,2]$ 中，$A_n=\{0,1\}$ 和 $B_n=\{0,1+1/n\}$ 都收敛到 $\{0,1\}$，但逐项交集始终是 $\{0\}$。这里没有空交集，失败来自靠近的两个点从未恰好重合。

## 练习

<div data-mb-exercise="hcs02-diameter">

**2.1。** 对 $A,B\in\mathcal K(X)$，证明
$|\operatorname{diam}A-\operatorname{diam}B|\le2d_H(A,B)$。在实线上给一个达到等号且 $d_H(A,B)>0$ 的例子。

</div>

<div data-mb-exercise="hcs02-nested-intervals">

**2.2。** 对 $A_n=[0,1/n]\cup\{2\}$，求 $\bigcap_n A_n$ 以及 $d_H(A_n,\bigcap_m A_m)$，并说明是哪一个方向的距离决定了这个数值。

</div>

<div data-mb-exercise="hcs02-noncompact-ambient">

**2.3。** 对 $X=\mathbb R$，用一列单点紧集说明非紧的环境空间未必能用定理 2.2 选出收敛子列。证明若 $\mathcal K(X)$ 紧致，则 $X$ 必紧致。

</div>

<div data-mb-exercise="hcs02-intersection-counterexample">

**2.4。** 核对正文中有非空交集的反例，算出原两列到其极限的距离，以及逐项交集到极限交集的距离。再在同一空间改动 $B_n$，给出两列极限相交而逐项完全不交的例子。

</div>

<div data-mb-exercise="hcs02-map-induced">

**2.5。** 设 $f:X\to Y$ 是两个度量空间之间的 $L$-Lipschitz 映射。证明它把非空紧集送到非空紧集，且
$d_H(f(A),f(B))\le Ld_H(A,B)$。用 $f(t)=t^2$ 在 $[0,1]$ 上的估计，比较 $A_n=\{k/n:0\le k\le n,\ k\in\mathbb Z\}$ 的像与 $[0,1]$。

</div>
