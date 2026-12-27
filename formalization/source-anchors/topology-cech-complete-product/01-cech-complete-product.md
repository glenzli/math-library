# #h-5892423512dc02b5 Čech 完备空间的可数乘积

教材《点集拓扑》第 186 章定理 186.2；固定原文及哈希见来源索引。

定理 #h-892b880993a9c028（Čech 完备空间的可数乘积）：设 $I$ 可数，每个非空空间 $X_i$ 均存在一个紧 Hausdorff 空间 $K_i$ 以及稠密嵌入 $e_i:X_i\to K_i$，且 $e_i(X_i)$ 是 $K_i$ 中的 Gδ 集。则取乘积紧 Hausdorff 空间 $K=\prod_{i\in I}K_i$，逐坐标映射 $e:\prod_{i\in I}X_i\to K$ 是稠密嵌入，并且其像是 Gδ 集。因此乘积空间 Čech 完备。

证明。乘积紧性与 Hausdorff 性由 Tychonoff 定理和乘积拓扑给出。逐坐标嵌入诱导原有乘积拓扑，且其像稠密。设 $\pi_i:K\to K_i$ 是连续投影，则
$$
\operatorname{im}(e)=\bigcap_{i\in I}\pi_i^{-1}(\operatorname{im}(e_i)).
$$
每个逆像是 Gδ 集，而可数个 Gδ 集的交仍为 Gδ，故结论成立。这里没有要求各因子的紧化来自相同空间，也没有推广至不可数指标集。
