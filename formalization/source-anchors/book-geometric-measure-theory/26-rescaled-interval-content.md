# #h-89d11571a841ee7e 实区间的尺度渐近

习题 #h-fc29913d90ffe4e4（区间的尺度渐近）：　设 $L>0$、$0<s<1$。证明对每个 $\delta>0$，
$$
L\le\delta^{1-s}\mathcal H_\delta^s([0,L])\le L+\delta,
$$
并求中间一项在 $\delta\downarrow0$ 时的极限。

解答 #h-fdd0d60b41cd10e4（对应 @h-fc29913d90ffe4e4）：对同一集合 $[0,L]$，在命题 1.8 中比较 $s$ 与 $1$，再用命题 1.7，得到
$$
L=\mathcal H_\delta^1([0,L])
\le\delta^{1-s}\mathcal H_\delta^s([0,L]).
$$
为得上界，取 $m=\lceil L/\delta\rceil$，把 $[0,L]$ 等分为 $m$ 个闭段。每段的直径 $L/m$ 不超过 $\delta$，故由定义 1.1，
$$
\mathcal H_\delta^s([0,L])\le m(L/m)^s\le m\delta^s.
$$
乘以 $\delta^{1-s}$，得到上界 $m\delta\le L+\delta$。两端在 $\delta\downarrow0$ 时都趋于 $L$，所求极限就是 $L$。
