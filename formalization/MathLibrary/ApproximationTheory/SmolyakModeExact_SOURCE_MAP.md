# Approximation theory — Ch.71 full paired exact 2D sparse Fourier mode

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Exercise5 lines183–187 and full answer3922–3928.

- h-38e7e2e2fa9c47f4: 完整原习题5及配答：真实二维 Fourier 模式等于 exp(i(k1x1+k2x2))；双非零频率仅四层响应1,−1,−1,1、其它零，v2(|k1|)+v2(|k2|)+2≤L 时真实稀疏公式精确积分；单非零频率方向的阈值恰为 v2(|ki|)+1，未达时 A_L=1 而实际积分0；双零频总精确。 从已验真实有限 dyadic 差值算子 mD 与单位根的 padicValNat 唯一响应出发，对真实 oSparse 逐层四个整数坐标指标精确求和；逐项等式和两个零频分支均完整，真正归一 Lebesgue 盒积分复用既有零频定理，不假设抽象响应或遗漏低层反例。
