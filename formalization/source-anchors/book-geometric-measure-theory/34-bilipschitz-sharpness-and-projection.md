# #h-4116f8e62140b3d1 双 Lipschitz 测度界、等号与投影

习题 #h-c462f8745a0afd54（双 Lipschitz 测度界与一侧反例）：设 $f:X\to Y$ 是度量空间之间的映射，且存在 $0<m\le L<\infty$，使任意 $x,x'\in X$ 满足
$$
m d_X(x,x')\le d_Y(f(x),f(x'))\le Ld_X(x,x').
$$
证明对任意 $E\subset X$ 和 $s>0$，
$$
m^s\mathcal H^s(E)\le\mathcal H^s(f(E))\le L^s\mathcal H^s(E).
$$
在 $s=1$ 时，分别给出达到两端等号的例子。若去掉左侧的距离假设，即使最小 Lipschitz 常数为 $1$，对 $\mathcal H^1$ 还有统一的正下界因子吗？

解答 #h-9f8ee6031d5854c9（对应 @h-c462f8745a0afd54）：右侧距离条件使 $f$ 成为 $L$-Lipschitz 映射，命题 3.2 立即给出测度上界。左侧条件和 $m>0$ 保证 $f$ 单射，且逆映射 $f^{-1}:f(X)\to X$ 满足
$$
d_X(f^{-1}(y),f^{-1}(y'))\le m^{-1}d_Y(y,y')\qquad(y,y'\in f(X)).
$$
在 $f(X)$ 上用诱导度量，对逆映射及集合 $f(E)$ 应用命题 3.2，得到
$$
\mathcal H^s(E)\le m^{-s}\mathcal H^s(f(E)).
$$
诱导度量下的覆盖费用与在 $Y$ 中相同，所以这正是所求下界。

当 $s=1$ 时，取 $X=Y=\mathbb R$、$E=[0,1]$。用 $f(t)=mt$ 得到左端等号，用 $f(t)=Lt$ 得到右端等号，因为命题 3.3 分别给出像区间的长度 $m,L$。

只有上侧距离条件时，没有统一的正下界因子。例如欧氏平面上的投影 $(x,y)\mapsto x$ 的最小 Lipschitz 常数为 $1$：它不放大距离，且在水平点对上保持距离。但它把长度为 $1$ 的竖直线段压成一点。由命题 3.7，原线段的 $\mathcal H^1$ 为 $1$，像的 $\mathcal H^1$ 为零。
