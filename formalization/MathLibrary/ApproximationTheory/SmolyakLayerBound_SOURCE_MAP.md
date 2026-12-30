# Approximation theory — Ch.71 scalar layer zeta bound

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source lines48–65: actual dyadic mode response weighted by original algebraic decay, exact zero layer and positive-layer zeta bounds with signed multiples reindexing. 67–94 tensor and full exercise2 reserved for later. No shared entry change.

- 48–65 theorem h-909fd87ab2edc83b: 真实逐层 b_l=∑_k(1+|k|)^(−s)|Δ_l e_k|，零层精确 1+2∑_{k≥1}(1+k)^−s≤1+2ζ(s)，正层精确支撑被非零 2^(l−1) 整数倍包含，严格重索引的双边和与原上界 2^(s+1)ζ(s)2^(−s l)，并给统一 C_s 指数控制。 实际已证 xDelta 和 xMode、标准 Mathlib p-series 定义 ζ(s) 为正整数无条件和，精确有限/无限求和重索引、真实非负实幂单调性；C_s为辅助并保留67行张量差定义、67–94和习题2完整配答到下一批，不重复计数。
