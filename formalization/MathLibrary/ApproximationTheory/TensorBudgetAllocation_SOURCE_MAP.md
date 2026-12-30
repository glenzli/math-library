# Approximation theory — Ch.70 anisotropic tensor budget exact relaxed optimum and integer rounding

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source lines89–107 and paired ex4. Actual finite dimension, product budget, real relaxation, positive integer allocation, exact direction exponent and exponential rounding bound. No claim to multidimensional Fourier or minimax theorem or lines109–115. No shared entry change.

- 89–107 theorem h-2c2f9a6525648630: 有限维 d≥1 下具有真实正带宽 a_i 及总张量点数预算 P：最小方向指数 s≤T=(P∏a_i)^(1/d)，正实松弛 N_i=T/a_i 恰饱和预算并各方向等指数；T≥max a_i 时正整点数 floor(T/a_i)，预算不超 P 且最小指数在[T−max a_i,T]。 实际 Fin d 各方向乘积、有限最小最大值、真实实幂及正整数点数；独立89–107预算结论完整，不计109–115实际 minimax 量级，未证明多维Fourier或网格minimax。
- 137–141 exercise h-ea7fba65a688bf83: 证明 s^d≤∏(a_i N_i)≤P∏a_i=T^d、真实松弛最优及正整数下取整预算与精确逐方向损失，指数项的乘法损失至多 exp(max a_i)，与固定噪声最大值合并同样受此常数控制。 配答3827–3831全部预算/下取整核心结论、细节由本模块真实证明；最后指数损失固定常数倍显式验证，不将尚未形式化的实际张量 minimax 定理当成已证明。
