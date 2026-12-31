# Approximation theory — Ch.73 actual critical cosine lower bound

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source lines128–133; no exercise count.

- 128–133 theorem h-f5e9d2684348b74a: 实际临界正负频率有限实余弦，频率配对互斥且恰2 binom(L,m−1)个；每个允许系数恰M hMajor，平滑零频因子恰1；精确恢复真实 Fourier 系数，实际积分为零，同号加权求积，误差为幅值和，故实际系数类最坏误差 sSup≥2M binom(L,m−1)2^(−s(L+1))。 复用已验 f_mode_complete 与 w_major_lower，真实有限支集不相交、真实各向异性 hClass，积分恢复正交关系与同号响应，显式 witness 和已验 q_bound 保证真实误差集有上界。仅计128–133，不计节点数渐近和Ex4。
