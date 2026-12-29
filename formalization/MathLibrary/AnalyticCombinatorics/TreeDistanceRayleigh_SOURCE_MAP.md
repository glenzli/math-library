# 定理12.2：真实带标号树固定两点 Rayleigh 极限

固定版本 37c3c1b29ead8fc126872ee508b73188422f7a03，原文38–57、直接上下文14–19、32–36。稳定锚 h-4e08529b86095705。

| 原文义务 | 实际 Lean 证据 |
| --- | --- |
| 实际图距归一、真实均匀有限树尾与 CDF | normalizedTreeDistance, normalizedTreeDistance_gt_iff, normalizedDistanceTail_actual, normalizedDistanceTail_product, normalizedDistanceCDF_actual |
| 真实阈值缩放与统一对数误差 | rayleighThreshold_rounding, distanceThreshold_sqrt_limit, distanceThreshold_n_limit, distanceThreshold_square_limit, distanceThreshold_cube_limit, distanceThreshold_half_eventually, distanceSumFactors, rayleigh_log_error, distanceProduct_log_error |
| 实际尾极限、真正概率测度、连续 CDF 与实际分布收敛 | normalizedDistanceTail_tendsto, actualRayleighVariable_measurable, actualRayleighMeasure_probability, actualRayleighMeasure_nonnegative, actualRayleighMeasure_tail, actualRayleighMeasure_cdf, actualRayleighMeasure_cdf_continuous, normalizedDistanceCDF_tendsto |
| 原 (12.5) 和统一所有 x 的 Gaussian 尾界 | distanceProduct_gaussian_bound, normalizedDistanceTail_gaussian_bound |
| 真实均匀有限平均层饼积分、可测性和支配收敛 | nonnegative_power_tail_integrable, nonnegative_power_tail_integral, normalizedDistanceTail_sum, normalizedDistanceMoment_layer_cake, normalizedDistanceMoment_integrand_measurable, rayleighMoment_integrable, normalizedDistanceMoment_tendsto_integral |
| 两个高斯积分及原期望、二阶矩比值 | rayleighMoment_first, rayleighMoment_second, normalizedDistanceMoment_actual, normalizedDistanceMoment_raw, scaledDistanceMean_rayleigh_limit, scaledDistanceSecondMean_rayleigh_limit |

本条按固定异标签实际图距离，使用真概率测度、有限均匀图树期望及实际 Bochner 积分；不存在以形式系数、点态极限替代概率及矩，或附加不实假设。两矩换元和归一严格验收，不计非整数矩练习12.4。固定 Lean4.29.1 / Mathlib5e932f97，源、公理核验见 JSONL。
