# Approximation theory — Ch.74 complete paired Exercise5 actual numeric anisotropic certificate

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete paired exercise5 132–136, solution4176–4188.

- 132–136 exercise h-684587c7cbbd132c: 完整配答5：真实Fin3指数(2,3,5)/权重(1,5/4,2)，最小指数2、唯一临界方向、m=1且高平滑两轴严格权重间隙；M=1、δ精确2^(−20)，实际对数ceil层10，实际偏差证书C₁δ、噪声证书121C₂δ，实际联合误差上界(C₁+121C₂)2^(−20)，且δ变量真实联合上界O(δ(1+log(1/δ))²)。固定预算真实差层计数、向下封闭、非减与有限全可行层，普通/真实合并L1锐证书均可取最小，且锐证书不大于原；合并实际最大噪声。 严格复用已验真实三维指数/权重、联合误差、保守ceil、预算与锐噪声结果，补足真实数值ceil10、偏差和噪声精确证书、真实函数观察误差与统一阶；完整对应132–136原题与4176–4188配答，不误称实际最优或算法minimax。
