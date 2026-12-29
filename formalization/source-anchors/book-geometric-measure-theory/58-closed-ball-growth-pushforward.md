# #h-b1ee10ff02ab8f99 推前测度的闭球质量界

习题 #h-c5a337cd197ebda7（推前测度的闭球质量界）：设 $\mu$ 集中在紧集 $E\subset\mathbb R^d$ 并满足式（6.1）。若连续映射 $T:E\to\mathbb R^k$ 满足 $|x-x'|\le L|T(x)-T(x')|$ 对所有 $x,x'\in E$ 成立，其中 $L>0$，证明推前测度 $T_*\mu$ 满足球增长界，给出新常数。若只假设 $T$ 是 Lipschitz 映射，这个结论是否仍成立？

解答 #h-d566caf5b766ec3a（对应 @h-c5a337cd197ebda7）：对任意 $\mathbb R^k$ 中的闭球 $\overline B(y,r)$，若 $E\cap T^{-1}(\overline B(y,r))$ 为空，其推前质量为零。否则取其中一点 $x_0$。对同一原像内任一点 $x$，有 $|T(x)-T(x_0)|\le 2r$，从而 $|x-x_0|\le2Lr$。因此
$$
T_*\mu(\overline B(y,r))\le\mu(\overline B(x_0,2Lr))
\le A(2L)^s r^s.
$$
连续性使原像可测，且 $T(E)$ 紧，推前测度集中在这个像集上。若只要求普通的 Lipschitz 上界，常值映射就给出反例：将非零总质量全部压到单点，任意小球的质量不会随半径趋零，故不可能满足任何正指数的球增长界。
