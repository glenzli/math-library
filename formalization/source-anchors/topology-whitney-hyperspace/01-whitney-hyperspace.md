# #h-3e6d457a2abdc974 超空间的 Whitney 尺度函数

教材《点集拓扑》第一百八十四章的原文、源哈希与 Lean 声明保存在对应来源索引。

定理 #h-d3c6183df3846f08（Whitney 函数存在性）：设 $X$ 为非空紧度量空间，$\mathcal K(X)$ 为其 Hausdorff 度量下的非空紧子集空间。则存在非负的 2-Lipschitz 函数 $\mu:\mathcal K(X)\to\mathbb R$，在任意单点集上为零，且若 $A\subsetneq B$ 则 $\mu(A)<\mu(B)$。因此 $\mu$ 连续。

证明。选取稠密点列 $p_n$，$n\ge0$。令 $\omega_n(A)$ 为 $d(p_n,\cdot)$ 在 $A$ 上的最大值减最小值。振幅非负且不超过 $X$ 的直径；单点振幅为零。Hausdorff 距离为 $r$ 的两紧集上，最大值至多相差 $r$，最小值亦然，因此振幅至多相差 $2r$。由正几何权重 $2^{-n-1}$ 的和为 1，$\mu(A)=\sum_{n=0}^{\infty}2^{-n-1}\omega_n(A)$ 收敛、非负、2-Lipschitz，且在单点集为零。若 $A\subsetneq B$，所有振幅弱增；取 $b\in B\setminus A$ 以及 $\delta=d(b,A)>0$，在 $b$ 的距离 $\delta/3$ 内选择稠密列元素。对应方向的最小距离在 $B$ 上严格更小，而最大距离不下降，所以该振幅严格增。该项权重严格正，故级数和严格增。对不可比较的两集，不要求其函数值相异。
