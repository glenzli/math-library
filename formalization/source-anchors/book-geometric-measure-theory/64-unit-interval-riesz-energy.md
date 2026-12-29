# #h-7b7063f93e41bf71 单位区间 Lebesgue 长度测度的 Riesz 能量

习题 #h-16a43c100b4417f7（单位区间 Lebesgue 长度测度的 Riesz 能量）：设 $\mu$ 是 $[0,1]$ 上的 Lebesgue 长度测度。求 $I_t(\mu)$ 对所有 $t>0$ 的值（允许为无穷）。说明为何对角线本身没有质量，仍可能有无穷能量。

解答 #h-c7e84fa4045939fb（对应 @h-16a43c100b4417f7）：由对称性和 Tonelli，把二维积分写在 $0\le y<x\le1$ 上的积分的两倍；对角线的二维 Lebesgue 测度为零。对 $0<t<1$，
$$
I_t(\mu)=2\int_0^1\int_0^x(x-y)^{-t}\,dy\,dx
=\frac{2}{1-t}\int_0^1x^{1-t}\,dx
=\frac{2}{(1-t)(2-t)}.
$$
若 $t\ge1$，内积分对任意 $x>0$ 都在 $y\uparrow x$ 时发散，故 $I_t(\mu)=+\infty$。发散来自任意接近对角线的一带点对，而不是只来自对角线本身。
