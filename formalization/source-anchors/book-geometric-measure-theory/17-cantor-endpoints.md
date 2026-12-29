# #h-47c9d46a79711b06 Cantor 集的稠密端点

习题 #h-2bd5e8d4c9744105（稠密的端点）：设 $D$ 是定义 2.1 中所有柱区间端点的集合。证明 $D\subset C$ 且 $D$ 在 $C$ 中稠密。对任意 $t>0$，只用正长度的区间构造覆盖，证明 $\mathcal H^t(D)=0$，并求 $\dim_H D$。

解答 #h-df365d8016dd5bb3（对应 @h-2bd5e8d4c9744105）：由命题 2.2，每个柱区间的端点都在 $C$ 中。给定 $x\in C$ 和 $\varepsilon>0$，取 $n$ 使 $\ell_n<\varepsilon$。因 $x\in C_n$，有一个第 $n$ 层柱区间含 $x$。它的任一端点都属于 $D$，与 $x$ 的距离不超过 $\ell_n<\varepsilon$。这就证明了稠密性。

每层只有有限个端点，因此 $D$ 可数。把端点列为 $d_1,d_2,\ldots$，允许重复。给定 $t>0$、$\delta>0$ 和 $\eta>0$，以 $d_i$ 为中心取长度为
$$
h_i=\min\{\delta,(\eta 2^{-i})^{1/t}\}
$$
的闭区间。它们都具有正长度，盖住 $D$，且直径不超过 $\delta$。总费用至多 $\sum_{i\ge 1}\eta 2^{-i}=\eta$。在固定 $\delta$ 时，$\eta$ 可以任意小。由第 2.1 节回顾的覆盖定义，$\mathcal H^t_\delta(D)=0$，取极限得 $\mathcal H^t(D)=0$。这对每个 $t>0$ 都成立，故 $\dim_H D=0$。
