# #h-57321d218a6be427 交叉并集的盒维数

习题 #h-128d5565d547e0fe（交叉并集的盒维数）：取例题 5.8 的 $A,B$，令 $I=[0,1)$，$X=(A\times I)\cup(I\times B)$。对任意 $\delta>0$，用 $M_\delta(A)$、$M_\delta(B)$、$M_\delta(I)$ 写出 $M_\delta(X)$ 的准确公式，再求 $\ell_X$ 和 $u_X$。提示：从 $k$ 变到 $k+1$ 时，$p(k)/k$ 一步能变多少？

解答 #h-0e9e29dc7db7d19b（对应 @h-128d5565d547e0fe）：固定 $\delta>0$，简记 $a=M_\delta(A)$、$b=M_\delta(B)$、$m=M_\delta(I)$。由回顾 5.2，两个部分占用的指标集分别是 $\Gamma_\delta(A)\times\Gamma_\delta(I)$ 和 $\Gamma_\delta(I)\times\Gamma_\delta(B)$。因为 $A,B\subset I$，这两个指标集的交正是 $\Gamma_\delta(A)\times\Gamma_\delta(B)$。对指标集的并计数，得到
$$
M_\delta(X)=m(a+b)-ab.
$$
特别地，$m\max\{a,b\}\le M_\delta(X)\le 2m\max\{a,b\}$：下界来自较大的那一部分，上界来自两部分格数之和。

在尺度 $2^{-k}$，$I$ 恰占 $2^k$ 格。由引理 5.7 及例题 5.8 的位置分配，$a=2^{p(k)}$、$b=2^{k-p(k)}$。令 $q(k)=p(k)/k$，则
$$
1+\max\{q(k),1-q(k)\}
\le h_X(2^{-k})
\le 1+\max\{q(k),1-q(k)\}+\frac1k.
$$
中间的最大值项不超过 $1$，且在奇数块末趋于 $1$，故 $u_X=2$。它也不少于 $1/2$，因而 $\ell_X\ge3/2$。

还需找到最大值项接近 $1/2$ 的尺度。因为 $p(k+1)-p(k)$ 只能是 $0$ 或 $1$，
$$
q(k+1)-q(k)=\frac{p(k+1)-p(k)-q(k)}{k+1},
\qquad
|q(k+1)-q(k)|\le\frac1{k+1}.
$$
充分大的奇数块末有 $q>1/2$，紧接着的偶数块末有 $q<1/2$。在两者之间，取第一个满足 $q(k)\le1/2$ 的 $k$。由前一步仍有 $q(k-1)>1/2$，可知 $0\le1/2-q(k)\le1/k$。这些 $k$ 趋于无穷，沿它们最大值项趋于 $1/2$。按 5.2 节的二进尺度公式，$\ell_X=3/2$。
