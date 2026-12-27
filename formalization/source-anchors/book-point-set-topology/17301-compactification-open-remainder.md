# #h-ba5ad483700ee5ef 局部紧空间在紧化中是开子空间

教材《点集拓扑》第173章命题173.1；固定原文及哈希见来源索引。

命题 #h-44dd3d270cab47c8（局部紧空间在紧化中开及余部非空紧闭）：设 $X$ 非紧局部紧 Hausdorff，$K$ 为其紧 Hausdorff 紧化，实际嵌入 $e:X\to K$ 稠密。则 $e(X)$ 在 $K$ 中开，且余部 $K\setminus e(X)$ 非空、闭、紧。

证明。任取 $x\in X$，选紧集 $C$，使 $x\in\operatorname{int}C$。由嵌入诱导拓扑，找到 $K$ 中开集 $O$，使 $e^{-1}(O)=\operatorname{int}C$。由于 $e(C)$ 为紧 Hausdorff 目标中的闭集，若 $O\setminus e(C)$ 非空，则它是非空开集，与稠密 $e(X)$ 相交。该交点对应的原空间点既在 $\operatorname{int}C$ 中又不在 $C$ 中，矛盾。因此 $e(x)\in O\subseteq e(C)\subseteq e(X)$，这对每个原空间点成立，故像开。余部是紧空间闭子集，故紧闭；若余部为空，则 $e$ 为到 $K$ 的满射嵌入，$X$ 与 $K$ 同胚，原空间紧，与假设矛盾。
