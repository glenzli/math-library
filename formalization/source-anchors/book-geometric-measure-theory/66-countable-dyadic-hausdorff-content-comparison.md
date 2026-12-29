# #h-72bc08234141495f 二进内容与 Hausdorff 内容

习题 #h-d45ec8d67ccc514d（有限与可数二进内容的比较）：沿用固定根格 $Q_0$，设 $D_s(E)$ 为所有有限或可数个二进子格覆盖 $E$ 时的 $\sum_Q\ell(Q)^s$ 的下确界。证明
$$
d^{-s/2}\mathcal H_\infty^s(E)\le D_s(E)\le 3^d2^s\mathcal H_\infty^s(E).
$$
构造上界时说明如何处理直径为零的盖片。

解答 #h-76f76aa61c1d0b4d（对应 @h-d45ec8d67ccc514d）：每个二进格 $Q$ 都是直径 $\sqrt d\,\ell(Q)$ 的盖片。对任意二进覆盖用 $\mathcal H_\infty^s(E)$ 的定义得到左边不等式。为证明右边，固定任意有限总费用的覆盖 $E\subset\bigcup_iU_i$，先用 $U_i\cap E$ 替代原盖片，删去空集。各新盖片位于根格内，直径不超过原值。

对直径为 $t\in(0,L]$ 的盖片，选二进层使 $t\le\ell<2t$。任一坐标的跨度不超过 $t$，所以至多遇到三个该层格子的坐标区间；这给出至多 $3^d$ 个二进格，总费用不超过 $3^d2^s t^s$。若 $t>L$，直接用根格，费用 $L^s\le t^s$。若 $t=0$，盖片只是一个点；它在根格里，所以可用含该点的任意深层子格。给所有这类盖片依次分配上界 $\varepsilon 2^{-i}$，取格子足够小使其费用低于对应上界。这样对整个覆盖得到总费用不超过 $3^d2^s\sum_i(\operatorname{diam}U_i)^s+\varepsilon$ 的二进盖法。先取原覆盖费用下确界再令 $\varepsilon\downarrow0$，即得右边。
