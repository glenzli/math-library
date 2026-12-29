# #h-26cd10106ec62be2 Cantor 柱集的缩放

习题 #h-9e179d6afee72afe（柱集的缩放）：设 $m\ge 1$，$w\in\{0,1\}^m$。证明 $C_w=a_w+3^{-m}C$，再从覆盖定义出发，证明对每个 $t>0$，
$$
\mathcal H^t(C_w)=3^{-mt}\mathcal H^t(C).
$$

解答 #h-c57af2d2a88230d5（对应 @h-9e179d6afee72afe）：令 $T_w(x)=a_w+3^{-m}x$。若 $v$ 长为 $n$，用 $wv$ 表示把 $v$ 接在 $w$ 后得到的字。由定义 2.1，
$$
a_{wv}=a_w+3^{-m}a_v,\qquad I_{wv}=T_w(I_v).
$$
一个第 $m+n$ 层的柱区间若不以 $w$ 为前缀，就包含在另一个第 $m$ 层柱区间中。由命题 2.2，它与 $I_w$ 不交。因此 $C_{m+n}\cap I_w=T_w(C_n)$。早于第 $m$ 层的各层都包含 $I_w$，所以对 $n\ge 0$ 取交集，由 $T_w$ 的一一对应性得到 $C_w=T_w(C)$。

对任意 $\delta>0$，$T_w$ 将 $C$ 的直径不超过 $3^m\delta$ 的覆盖变为 $C_w$ 的直径不超过 $\delta$ 的覆盖。费用乘以 $3^{-mt}$，因为每个覆盖集的直径都乘以 $3^{-m}$。反过来，$T_w^{-1}$ 能把每个这样的 $C_w$ 的覆盖变回 $C$ 的覆盖。两边取下确界，便有
$$
\mathcal H^t_\delta(C_w)=3^{-mt}\mathcal H^t_{3^m\delta}(C).
$$
令 $\delta\downarrow0$，得到所求等式。特别地，当 $t=s$ 时，缩放因子为 $2^{-m}$。
