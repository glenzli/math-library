# 练习11.5：真实阈值稀有单点与全图出现

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，11_random_labelled_tree_degree_statistics.md 104–108，与 SOLUTIONS.md 781–785 对齐。稳定锚 h-df5595251c46590c。直接单盒推导，不引用最大度定理结论。

| 原源义务 | 实际 Lean 证据 |
| --- | --- |
| 任意固定标签真点概率、尾概率及均值 | thresholdP_actual, pointP_actual, countMinusOne_mean, thresholdP_markov |
| 真实变阈值单点质量及渐近 | pointP_factorial_identity, fallingProduct_identity, fallingProduct_bounds, residualPower_bounds, rarePoint_limit_general |
| 原 floor √log n 尺度与下阶乘增长 | sqrtLogThreshold_atTop, sqrtLogThreshold_sq, sqrtLogThreshold_div_sqrt_limit, sqrtLogThreshold_point_limit, logFactorial_upper, sqrtLogThreshold_logFactorial_limit, sqrtLogThreshold_factorialRatio_atTop |
| 真实阈值计数期望及方差、Chebyshev | thresholdCount_indicator_sum, thresholdIndicator_cov_diag, thresholdIndicator_cov_off, thresholdCount_mean, thresholdVariance_bound, thresholdVariance_centered, thresholdNone_bound, thresholdSome_compl |
| 原两极限 | sqrtLogThreshold_single_limit, sqrtLogThreshold_mean_atTop, thresholdNone_limit_general, sqrtLogThreshold_some_limit |

原实际均匀图树、实际 C_i=D_i−1，从真单盒二项计算严格得到变量 k_n 的点概率渐近，再以真实阈值负相关控制方差并得到全图存在概率1。无额外独立性假设、无替代随机模型。Lean 4.29.1 / Mathlib5e932f97。
