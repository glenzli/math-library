# #h-a0fe8416fd555a6f 趋于零的幂次点列与盒维数

习题 #h-0579f90c9501a693（趋于零的点列）：给定 $\alpha>0$，令
$$
A_\alpha=\{0\}\cup\{n^{-\alpha}:n=1,2,\ldots\}\subset\mathbb R.
$$
证明存在只依赖于 $\alpha$ 的常数 $c,C>0$，使所有充分小的 $r>0$ 都满足
$$
c\,r^{-1/(1+\alpha)}\le N_r(A_\alpha)\le C\,r^{-1/(1+\alpha)},
$$
并求其盒维数。提示：把相邻点仍能分开的部分与靠近零的尾部区别处理。

解答 #h-532aca1a7a6465b1（对应 @h-0579f90c9501a693）：记 $p=1/(1+\alpha)$。先取 $0<r<1$，令 $m=\lceil r^{-p}\rceil$。用 $m$ 个单点盖住前 $m$ 项，其余点连同 $0$ 都在 $[0,m^{-\alpha}]$ 中。这个区间可以等分成 $\lceil m^{-\alpha}/r\rceil$ 个长度不超过 $r$ 的闭区间。因为
$$
\frac{m^{-\alpha}}{r}\le r^{\alpha p-1}=r^{-p},
$$
所以 $N_r(A_\alpha)\le 2r^{-p}+2\le 4r^{-p}$。

为得到下界，令 $X=(\alpha/(2r))^p$，并取 $m'=\lfloor X\rfloor$。当 $r$ 充分小时，$X\ge2$，从而 $m'\ge X/2$。函数 $x^{-\alpha}$ 在每个 $[n,n+1]$ 上连续、在内部可导。由微分中值定理，对 $1\le n<m'$ 有
$$
n^{-\alpha}-(n+1)^{-\alpha}
\ge\alpha(n+1)^{-\alpha-1}
\ge\alpha(m')^{-\alpha-1}
\ge 2r.
$$
因此前 $m'$ 项两两至少相距 $2r$，一块直径不超过 $r$ 的集合至多盖住其中一点。故
$$
N_r(A_\alpha)\ge m'\ge \tfrac12(\alpha/2)^p r^{-p}.
$$
上下界都已得到。在 $r_n=2^{-n}$ 上应用命题 4.4 的幂次判据，得 $\dim_{\mathrm B}A_\alpha=1/(1+\alpha)$。
