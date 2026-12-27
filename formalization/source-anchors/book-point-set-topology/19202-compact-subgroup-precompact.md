# #h-704d783b7f5b28f6 紧拓扑群子群的预紧性

《点集拓扑》第192章命题192.2，固定原文及严格独审哈希见来源索引。

命题 #h-39dd92c50fea7e69（紧群子群预紧）：设 $K$ 为紧 Hausdorff 拓扑群，$G\le K$ 为任意子群，采用子空间拓扑，不要求 $G$ 为闭子群。对每个含单位元的开邻域 $U\subseteq G$，存在有限子集 $F,H\subseteq G$，使 $FU=G$ 且 $UH=G$。

证明。由子空间拓扑取 $K$ 中含单位元的开邻域 $W$，使 $G\cap W=U$。令 $V=W\cap W^{-1}$ 为对称开邻域。对 $x\in\overline G$，其开邻域 $xV$ 与 $G$ 相交，取 $g\in xV\cap G$，由对称性 $x\in gV$。于是由 $G$ 中元素作中心的这些左平移开集覆盖 $\overline G$。由于环境 $K$ 紧，其闭子集 $\overline G$ 紧，真实有限子覆盖给出 $F\subseteq G$。对 $x\in G$，若 $x\in gV$，则 $g^{-1}x\in G\cap V\subseteq U$，得到 $FU=G$。对 $U^{-1}$ 做同一论证后取逆，即得到有限右平移覆盖 $UH=G$。Lean 使用真实 Mathlib Group、Subgroup、继承拓扑、实际闭包与紧性；证明有限中心确属子群、左右两覆盖真实等式，不要求子群闭或群交换。
