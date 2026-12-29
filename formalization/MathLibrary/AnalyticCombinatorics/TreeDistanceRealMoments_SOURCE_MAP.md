# 练习12.4：真实随机树归一图距离任意正实数矩

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，原练习88–92、解答 SOLUTIONS.md 807–811、定理12.2直接上下文38–57。稳定锚 h-594a6b6fb319fc1a。

| 原文及配答义务 | 真 Lean 证据 |
| --- | --- |
| 真实均匀图树归一距离实数次矩、任意异标签 | normalizedDistanceRealMoment, normalizedDistanceRealMoment_actual |
| r>0（含 r<1）真实层饼可积、区间实幂积分、有限均值积分交换 | real_rpow_tail_integrable, real_rpow_tail_integral, normalizedDistanceRealMoment_layer_cake |
| 实际可测、原 uniform Gaussian 控制、任意正实数的真实 DCT | normalizedDistanceRealMoment_integrand_measurable, rayleighRealMoment_integrable, normalizedDistanceRealMoment_tendsto_integral |
| 复用 Mathlib 实际 Gamma 代换及精确极限 | rayleighRealMoment_gamma, normalizedDistanceRealMoment_gamma_limit |
| 真有限均匀罕见远尾反例、真实 Dirac CDF 与实际 r 次矩不收敛 | rareMomentVariable, rareMomentCDF, rareMomentRealMean_one, rareMomentCDF_tendsto_dirac, rareMoment_dirac_moment_zero, rareMoment_not_moment_convergence_to_dirac |

全实 r>0（没有整数限制），真实积分与实际森林图距概率。配答的真实原点及远尾可积、Gamma 代换和为什么弱收敛不够的所有要求严格证明。Mathlib 已有 Gamma 公式精确复用，不重复建造。固定 Lean4.29.1 / Mathlib5e932f97，源答公理验收见 JSONL。
