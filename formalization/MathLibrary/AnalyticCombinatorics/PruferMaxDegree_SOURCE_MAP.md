# 定理11.4：真实随机标号树最大度尺度

固定原教材 37c3c1b29ead8fc126872ee508b73188422f7a03，11_random_labelled_tree_degree_statistics.md 47–76，稳定定理锚 h-9b581c4c3bdf22ec。此定理本身无配对习题答案；原证明完整核验，已验证练习11.4/11.5只作为精确依赖。

| 源义务 | 实际 Lean 证据 |
| --- | --- |
| 真图最大度与最大 Prüfer 次数；真实阈值事件 | maxPruferCount, actualMaxDegree, actualMaxDegree_eq, maxPruferCount_threshold, maxThreshold_probability, maxBelowThreshold_probability, maxThreshold_empty |
| 指定 k 个位置真概率、双重 union bound | wordThreshold_union_bound, thresholdP_union_bound, thresholdSome_le_mean, factorial_choose_bound, maxThreshold_union_bound_full |
| b=log n/log log n 真尺度、上下 floor/ceil | maxDegreeScale_atTop, maxRoundedThreshold_bounds, maxRoundedThreshold_ratio, maxRoundedThreshold_real_atTop, maxRoundedThreshold_log_ratio, maxRoundedThreshold_klogk_ratio |
| 精确 Stirling 对数与原 O(log k) | logStirlingError_limit, logStirling_original_error_bound, maxRoundedThreshold_logFactorial_ratio |
| 原 k=o(√n)、真实乘积对数 O((k²+k)/n)、点概率渐近 | maxRoundedThreshold_div_sqrt_limit, fallingProduct_log_original_bound, maxRoundedThreshold_log_product_bound, maxRoundedThreshold_log_product_limit, maxRoundedThreshold_point_limit |
| 真上界与真下界失败概率、最终任意 ε 概率收敛 | maxUpperThreshold_limit, maxLowerThreshold_limit, maxDegreeDeviation_event_bound, actualMaxDegree_scale_probability |

完整原定理，以真实有限均匀图树的最大图度及事件概率为对象。对任意 ε>0 真实偏差概率趋0，明确 Δ=M+1 及取整误差；所有上界与下界成立，不假设各标签计数独立。使用已核验实际负相关和变阈值连续渐近；实际 Mathlib Stirling 证明，非来源含糊的渐近假设。Lean4.29.1 / Mathlib5e932f97。
