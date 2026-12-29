# #h-35e8d2a6cd2e8c91 曲线的参数变差和轨迹测度

## #h-e528328926b7ed34 参数长度

定义（参数长度）：设 $X$ 是度量空间，$\gamma:[a,b]\to X$ 连续，且 $a<b$。定义
$$
\ell(\gamma)=
\sup_{a=t_0<t_1<\cdots<t_n=b}
\sum_{j=1}^n d_X(\gamma(t_{j-1}),\gamma(t_j)),
$$
其中上确界取遍所有有限划分，允许为 $+\infty$。若 $a=b$，定义 $\ell(\gamma)=0$。这里的和沿参数次序计算，并不把重复经过的点合并。

## #h-6fc17336f640552a 轨迹的 Hausdorff 测度

命题 #h-3b73b3e7358ef895（轨迹测度不超过参数长度）：对度量空间 $X$ 中的任一连续曲线 $\gamma:[a,b]\to X$，其中 $a\le b$，有
$$
\mathcal H^1(\gamma([a,b]))\le\ell(\gamma).
$$

**证明。** 单点参数区间的情形两边都是零。若 $a<b$，固定 $\delta>0$。由 $\gamma$ 在紧区间上的一致连续性，可取足够细的划分，使每个 $B_j=\gamma([t_{j-1},t_j])$ 的直径不超过 $\delta$。每个 $B_j$ 都是紧集，故其直径由一对像点取到。取这对点在该参数小区间内的时刻 $u_j\le v_j$。把所有这些时刻插入划分，去掉重复时刻。若 $u_j<v_j$，两者在细化后的划分中相邻；若相等，相应直径为零。因此细化后的距离和至少为 $\sum_j\operatorname{diam}B_j$。由定义 3.8，
$$
\mathcal H^1_\delta(\gamma([a,b]))\le\sum_j\operatorname{diam}B_j\le\ell(\gamma).
$$
令 $\delta\downarrow0$ 即得结论。
