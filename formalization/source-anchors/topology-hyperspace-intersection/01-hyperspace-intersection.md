# #h-f9fd0ab8a095112f Hausdorff 超空间交集的单向极限控制

教材《点集拓扑》第一百八十四章命题 184.2；固定原文与哈希见来源索引。

命题 #h-0baec7b9542fcf03（交集的极限点包含与最终不交）：设 $X$ 为度量空间，$A_n,B_n,A,B$ 为 $X$ 的非空紧子集，$A_n\to A,B_n\to B$ 均按 Hausdorff 度量收敛。对任意严格递增的自然数指标 $n_j$，若 $x_j\in A_{n_j}\cap B_{n_j}$ 且 $x_j\to x$，则 $x\in A\cap B$。另外，若 $A\cap B=\varnothing$，则存在 $N$，使每个 $n\ge N$ 都有 $A_n\cap B_n=\varnothing$。

证明。严格递增的指标趋于无穷，两个子序列的集极限不变。若 $x\notin A$，度量空间的正规性将两个闭集 $\{x\}$、$A$ 分离为互不相交的开邻域 $U,V$。点列最终在 $U$ 中；Hausdorff 度量诱导紧超空间上的 Vietoris 拓扑，包含于 $V$ 的紧集组成 $A$ 的开邻域，所以集列最终包含于 $V$。这与每个对应点属于相应集合矛盾，故 $x\in A$；同理 $x\in B$。若 $A,B$ 不交，则作为度量空间中的闭集也可用互不相交的开集 $U,V$ 分离。由同一 Vietoris 开邻域判据，充分大的 $n$ 同时满足 $A_n\subseteq U$ 和 $B_n\subseteq V$，故它们不交。这还表明不要求整个环境空间紧致；不意味着交集运算整体连续。
