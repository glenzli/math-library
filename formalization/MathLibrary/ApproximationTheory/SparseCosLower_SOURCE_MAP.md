# Approximation theory — Ch.72 actual real cosine coefficient class and sharp lower bound

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Source lines24–35; exercise1 lines119–123 and full answer3932–3952.

- 24–35 theorem h-f73827733d19dcd7: 实际有限实余弦叠加 f_L=2MΣ zMajor(k)cos(k·x)，非重叠正负频率支持且 Fourier 系数恰为允许上限 M zMajor、其余零；真实函数系数恢复、类成员、真实积分零、稀疏误差同号，精确误差为全部正负频率幅值和且 ≥2M binom(L,d−1)2^(−s(L+1))。 实际余弦经复指数展开，有限支持系数数组与真实绝对 Fourier 级数逐点一致，利用已有精确积分/系数恢复和真正差值算子，逐维实幂单调下界；不预设误差或全算法最优性。后续37–43最坏误差渐近另批。
- 119–123 exercise h-5dcc2b07bf3019c2: 完整习题1配答：真实正层数、实际坐标子集及其精确符号、唯全层遗漏及正负模式误差同号；实际实余弦构造、精确 Fourier 系数与类，逐项幂下界和完整累加锐下界。 使用真实有限支持两侧频率数的精确计数，真实 Fourier 逐点等式、真实归一积分和稀疏 A_L 下界；非零向量互异/符号不重叠由既有 tFreq 注入与本批 disjoint 支持严格核验。
