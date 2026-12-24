# 第一百八十二章　Fell 超空间与一点紧化的关系

将一个空间的闭子集本身作为点，就可以研究集合如何连续变动。在非紧空间中，如果用整空间上的 Hausdorff 距离比较闭集，无穷远逃离的点可能使距离无法缩小。本章定义适合局部变化的 Fell 拓扑，用一点紧化将其嵌入紧空间的 Vietoris 超空间，并在真度量空间上给出由截断距离函数生成的相容度量。

## 182.1 命中开集与避开紧集的拓扑

设 $X$ 为局部紧 Hausdorff 空间，记 $\mathcal F(X)$ 为其所有闭子集组成的集合，特别包括空集。对任意开集 $U\subseteq X$ 及任意紧集 $K\subseteq X$，定义
$$
\mathcal H_U=\{F\in\mathcal F(X):F\cap U\ne\varnothing\},
\qquad
\mathcal M_K=\{F\in\mathcal F(X):F\cap K=\varnothing\}.
\tag{182.1}
$$
以全部这些集合为子基所生成的拓扑称为 Fell 拓扑。一个基本开邻域由有限多个命中要求和有限多个避开要求的交给出；由于有限个紧集的并仍紧，可将避开要求合成一个。

例如空集不属于任何 $\mathcal H_U$，但属于每个 $\mathcal M_K$，所以其邻域基仅由避开某个固定紧集组成。这与上一章的集合极限相符：在非紧空间中闭集沿无穷远逃走时，可以最终避开每个固定紧集，而收敛到空集。

由子基的收敛判据，闭集列 $F_n$ 在此拓扑中收敛到 $F$ 当且仅当对每个与 $F$ 相交的开集 $U$，$F_n$ 最终命中它；对每个与 $F$ 不交的紧集 $K$，$F_n$ 最终避开它。在真度量空间中，命题181.2已经表明这恰等价于 Kuratowski 收敛。

## 182.2 将闭集加上同一个无穷远点

令 $Y=X^+$ 为第9章的一点补充紧空间，即在 $X$ 中加入一个新点 $\infty$，其开邻域为 $Y\setminus K$（$K\subseteq X$ 紧）。若 $X$ 非紧，则是通常的一点紧化；若 $X$ 紧，则新点孤立。两种情形的 $Y$ 均为紧 Hausdorff，$X$ 为开子空间。

记 $\mathcal K(Y)$ 为 $Y$ 的非空紧子集的 Vietoris 超空间（第21章），其子基由命中 $Y$ 中开集及整体包含于 $Y$ 中开集的条件组成。定义
$$
\mathcal K_\infty(Y)=\{C\in\mathcal K(Y):\infty\in C\}.
$$

**定理182.1。** 映射
$$
\Theta:\mathcal F(X)\longrightarrow\mathcal K_\infty(Y),\qquad
\Theta(F)=F\cup\{\infty\},
\tag{182.2}
$$
将 Fell 拓扑与 Vietoris 拓扑在 $\mathcal K_\infty(Y)$ 上的限制同胚。

**证明。** 因 $F$ 在 $X$ 中闭而 $X$ 在 $Y$ 中开，所以 $X\setminus F$ 在 $Y$ 中开；其补 $F\cup\{\infty\}$ 在 $Y$ 中闭且非空，故紧。反向，若 $C$ 为含 $\infty$ 的紧集，$C$ 在 $Y$ 中闭，$F=C\cap X$ 为 $X$ 中闭集；显然 $C=F\cup\{\infty\}$。故 $\Theta$ 为双射。

现在比较子基。若 $O$ 为 $Y$ 中开集，Vietoris 命中条件 $\Theta(F)\cap O\ne\varnothing$：当 $\infty\in O$ 时自动成立，否则 $O\subseteq X$，正是 Fell 命中开集 $O$ 的条件。Vietoris 包含条件 $\Theta(F)\subseteq O$：当 $\infty\notin O$ 时无解；若 $\infty\in O$，则 $K=Y\setminus O$ 为紧闭子集且包含于 $X$，所以条件恰为 $F\cap K=\varnothing$，即 Fell 的避免条件。

反过来，每个 $X$ 的开集 $U$ 在 $Y$ 中也开且不含 $\infty$，所以 $\mathcal H_U$ 来自一个 Vietoris 命中条件；每个 $X$ 中紧集 $K$ 在 Hausdorff 的 $Y$ 中闭，且不含 $\infty$，所以 $\mathcal M_K$ 来自包含于开集 $Y\setminus K$ 的 Vietoris 条件。两种子基在双射下对应，故 $\Theta$ 为同胚。$\square$

这也解释了为什么 Fell 拓扑中允许空集：它在另一侧对应非空紧集 $\{\infty\}$，所以正好表示所有原空间内容都已逃到无穷远的情况。

## 182.3 真度量空间上的紧可度量性

**定理182.2。** 若 $X$ 是非空真度量空间，则 $\mathcal F(X)$ 在 Fell 拓扑下紧 Hausdorff 且可度量。

**证明。** 由命题177.1，$X$ 局部紧、$\sigma$ 紧且可分度量。可分度量空间第二可数（以可数稠密集为中心、有理半径的开球给出可数基）。固定 $o\in X$，整数半径的紧球穷竭 $X$，任意紧集都有界，故 $\{Y\setminus\overline B(o,n):n\ge1\}$ 是 $\infty$ 的可数邻域基。因此 $Y=X^+$ 是第二可数的紧 Hausdorff 空间。由第10章的可度量化定理，它可度量。若 $X$ 本身紧，这些邻域最终成为 $\{\infty\}$，同样给出第二可数性。

取 $Y$ 上一个相容度量。由于 $Y$ 紧，第21章的 Vietoris–Hausdorff 超空间定理保证 $\mathcal K(Y)$ 是紧度量空间。子空间 $\mathcal K_\infty(Y)$ 闭：不含 $\infty$ 的紧集恰满足包含于开集 $Y\setminus\{\infty\}$ 的 Vietoris 开条件。故 $\mathcal K_\infty(Y)$ 也是紧度量空间。由定理182.1，Fell 超空间 $\mathcal F(X)$ 与它同胚，所以紧 Hausdorff 且可度量。$\square$

作为直接结果，即使一列闭集的直径无界，也总存在 Fell 收敛子列。例如 $F_n=\{n,2n\}$ 在实线上 Fell 收敛到空集，其通常 Hausdorff 距离无法给出这个非空到空集的极限。

## 182.4 截断距离给出的显式度量

在非空真度量空间 $(X,d)$ 中固定 $o\in X$，记 $K_j=\overline B_d(o,j)$（$j\ge1$）。对闭集 $F,G$ 定义
$$
d_F(F,G)=\sum_{j=1}^\infty2^{-j}
\sup_{x\in K_j}|\rho_F(x)-\rho_G(x)|.
\tag{182.3}
$$
这里 $\rho_F$ 为第181章的截断距离函数。每项非负且不超过 $2^{-j}$，故级数收敛；对称性及三角不等式逐项成立。若 $d_F(F,G)=0$，所有 $K_j$ 上的函数值相同，而 $\bigcup_jK_j=X$，因此 $\rho_F=\rho_G$。根据 $F=\{\rho_F=0\}$，可知 $F=G$，故它确为度量。

**命题182.3。** 度量 (182.3) 诱导 Fell 拓扑。

**证明。** 若 $d_F(F_n,F)\to0$，对每个固定 $j$，对应项的上确界不超过 $2^j d_F(F_n,F)$，故趋于0。任意紧集 $K$ 包含于某个 $K_j$，所以截断距离在每个紧集上一致收敛。反过来若在各紧集上一致收敛，则对每个固定 $j$ 的上确界趋于0；先截去级数中足够长的尾巴（由 $\sum_{j>N}2^{-j}$ 一律控制），再让有限个前项趋于0，即得 $d_F(F_n,F)\to0$。由定理181.3，这两条件等价于 Kuratowski 收敛，亦即 Fell 收敛。

因此两拓扑具有完全相同的收敛序列。由定理182.2，Fell 拓扑可度量，而 (182.3) 本身也是度量；两可度量拓扑的开集可由收敛序列刻画：一个集合若不是开集，则其中某一点的每个 $1/n$ 球都含有补集点，得到从补集收敛到集合内的序列。故共用全部收敛序列意味着共用全部开集，于是两拓扑相同。$\square$

度量 (182.3) 将原空间中较远的变化通过权重控制，可以在统一有界的函数距离上表达 Fell 收敛。它不是原始无界集合间的全局 Hausdorff 距离，但与真度量空间中逐个紧区域观测集合变化的需求一致。

## 习题

<div data-mb-exercise="ch182-ex01">

**182.1** 证明 Fell 超空间中空集的邻域基为所有 $\mathcal M_K$（$K$ 紧），说明为什么在非紧空间中远去的单点列可能收敛至空集。

</div>

<div data-mb-exercise="ch182-ex02">

**182.2** 若 $X$ 本身为紧 Hausdorff 空间，证明空集是 Fell 超空间中的孤立点，并比较非空闭集上的 Fell 子基与 Vietoris 子基。

</div>

<div data-mb-exercise="ch182-ex03">

**182.3** 在实线上，取 $F_n=\{0,n\}$、$F=\{0\}$，利用 (182.3) 证明 $d_F(F_n,F)\to0$，而不需要逐项计算整个级数。

</div>

<div data-mb-exercise="ch182-ex04">

**182.4** 在非空真度量空间中，若 $F\ne G$ 为闭集，直接找出某个 $K_j$ 上截断距离函数不相同的点，并由此说明 (182.3) 的距离严格正。

</div>

<div data-mb-exercise="ch182-ex05">

**182.5** 给定实线上的闭集列 $F_n=\{(-1)^n\}$，说明 Fell 超空间紧性如何保证其有收敛子列，并给出至少两个不同的子列极限。

</div>
