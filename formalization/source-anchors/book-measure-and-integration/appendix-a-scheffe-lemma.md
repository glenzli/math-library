# #h-c2e308f37c7592df 第 47 章 Scheffé 引理

定理 #h-23287ac769b8072a（Scheffé 引理）：在同一测度 $\eta$ 下，设 $f_n,f\ge0$ 可积，且 $f_n\to f$ 几乎处处。如果 $\int f_n\,d\eta\to\int f\,d\eta$，那么

$$
\int |f_n-f|\,d\eta
=\int f_n\,d\eta+\int f\,d\eta-2\int\min(f_n,f)\,d\eta
\longrightarrow 0 .
$$

原因是 $\min(f_n,f)\to f$ 几乎处处，且始终由可积函数 $f$ 控制。反过来，$L^1$ 收敛显然推出积分收敛。若仅有依测度收敛（即对每个 $\epsilon>0$，$\eta\{|f_n-f|>\epsilon\}\to0$），结论也成立：从任意子列挑出指标 $n_k$ 使阈值 $2^{-k}$ 的异常集测度小于 $2^{-k}$；几乎每一点只落入有限多个异常集。所得子子列服从上面的证明。若原列的 $L^1$ 距离不趋于零，正下界子列便不会有这样的子子列。
