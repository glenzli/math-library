# #h-97154e98ede5c6ea 连续体超空间的闭性与紧性

教材《点集拓扑》第一百八十三章的原文定位、审阅源字节与 Lean 声明见本模块的来源索引。以 Mathlib 的 `TopologicalSpace.NonemptyCompacts X` 表示非空紧子集，度量取 Hausdorff 距离。

定理 #h-065380f172e36383（Hausdorff 极限保持连通性）：设 $X$ 为非空紧度量空间。其非空紧子集空间 $\mathcal K(X)$ 中的连通子集族
$$
\mathcal C(X)=\{A\in\mathcal K(X):A\text{ 连通}\}
$$
是闭集；若 $A_j\in\mathcal C(X)$ 且 $A_j\to A\in\mathcal K(X)$，则 $A$ 连通。$\mathcal C(X)$ 也是紧空间。

证明。若 $A$ 不连通，由闭集分离刻画及度量空间正规性，可取互不相交的开集 $U,V$ ，覆盖 $A$ 且各自与 $A$ 相交。由 Vietoris 子基条件，所有满足 $B\subseteq U\cup V$ 且同时命中 $U,V$ 的非空紧集形成 $A$ 的开邻域；其中没有连通集。因此 $\mathcal C(X)$ 的补开。闭集包含其中任意收敛序列的极限。最后利用紧度量空间的非空紧子集超空间紧性，闭子空间也紧。
