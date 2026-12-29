# #h-dd51ac965c0bdba1 Cantor 集同层覆盖

命题 #h-4a3246c105ccae36（同层柱集覆盖的上界）：设 $C$ 如定义 2.1，令 $s=\log 2/\log 3$。对每个 $\delta>0$，有 $\mathcal H^s_\delta(C)\le 1$；对每个 $t>s$ 和 $\delta>0$，有 $\mathcal H^t_\delta(C)=0$。因此 $\mathcal H^s(C)\le 1$，且 $\dim_H C\le s$。

**证明。** 第 $n$ 层的 $2^n$ 个柱集盖住 $C$。由命题 2.2，每个柱集的直径都是 $\ell_n$，所以这次覆盖在指数 $t>0$ 下的费用为
$$
2^n\ell_n^t=(2\cdot 3^{-t})^n.
$$
给定 $\delta>0$，所有满足 $\ell_n\le\delta$ 的层都可用。由于 $3^s=2$，当 $t=s$ 时，每次费用都等于 $1$。当 $t>s$ 时，固定 $\delta$ 后仍可让 $n$ 越来越大，费用趋于零。取覆盖费用的下确界，再令 $\delta\downarrow0$，就得到测度上界和维数上界。
