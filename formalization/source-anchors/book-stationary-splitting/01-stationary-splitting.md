# #h-f94419ebfbebdf59 后继基数上的驻集分拆

对应《逻辑与集合论》第二十章已独立审核的驻集分拆定理；以此前已核验的闭无界、驻集和压低引理为依赖。

定理 #h-b480e79ebd3047a5（后继基数的驻集分拆）：设 $\lambda$ 是任意无限基数，$\kappa=\lambda^+$，$S\subseteq\kappa$ 驻。存在族 $(P_\xi)_{\xi<\kappa}$，使每个 $P_\xi$ 驻，任意两个不同指标的成员互不相交，且 $\bigcup_{\xi<\kappa}P_\xi=S$。

证明：后继基数正则且不可数。每个 $\lambda\le\beta<\kappa$ 的基数为 $\lambda$，故选取双射 $e_\beta:\lambda\to\beta$。给定 $\xi<\kappa$，限制到 $S$ 中超过 $\max(\lambda,\xi)$ 的驻尾部。令 $f_\xi(\beta)=e_\beta^{-1}(\xi)$，其值低于 $\lambda$，当然低于 $\beta$，由压低引理有某一驻纤维。因为纤维驻所以非空，纤维指标 $i_\xi$ 确实低于 $\lambda$。映射 $\xi\mapsto i_\xi$ 的某一纤维有基数 $\kappa$，这是无限基数的后继情形的鸽巢原理。选取该纤维与 $\kappa$ 间真正的双射，将这些驻纤维按 $\kappa$ 编号。在同一个根指标处，任何 $\beta$ 的 $e_\beta$ 不会同时取两个不同的 $\xi$，这些驻纤维遂两两不交。把原集合余下的点并入编号为 $0$ 的驻纤维，保持驻性及互不相交，且并恰好为 $S$。
