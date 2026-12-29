# #h-86847d4c2512a181 可数集的小费用覆盖

例 #h-40c3cbc83eb9ae2e（用很小的费用覆盖可数集）：设 $n$ 为正整数，$E\subset\mathbb R^n$ 至多可数。证明对每个 $s>0$ 和 $\delta>0$，$\mathcal H_\delta^s(E)=\mathcal H^s(E)=0$。对于 $D=\mathbb Q\cap[0,1]$，进一步证明：任给 $\varepsilon>0$，即使用正长度的开区间作盖片，也能得到一个总费用不超过 $\varepsilon$ 的 $\delta$ 覆盖。

**解。** 先把 $E$ 中每个点各用一个单点集盖住。每块的直径都是 $0$，故在 $s>0$ 时总费用是 $0$。由定义 1.1 和定义 1.2，两个外测度值都是 $0$。

对于 $D$，利用有理数的可数性，将它列为 $q_1,q_2,\ldots$。在 $q_j$ 两侧取开区间
$$
U_j=(q_j-d_j/2,\ q_j+d_j/2),\qquad
d_j=\min\{\delta,(\varepsilon 2^{-j})^{1/s}\}.
$$
这个区间包含 $q_j$，直径为正且不超过 $\delta$。这些区间盖住 $D$，而
$$
\sum_{j=1}^{\infty}w_s(U_j)=\sum_{j=1}^{\infty}d_j^s
\le\varepsilon\sum_{j=1}^{\infty}2^{-j}=\varepsilon.
$$
有理数在任意两个不同的实数之间都存在，所以 $D$ 的闭包是 $[0,1]$。不过，盖住一列稠密的点并不等于盖住它的闭包。下一节的下界将说明这一区别值多少费用。
<!-- /example -->
