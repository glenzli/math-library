# 定理14.2、练习14.4：实际无根森林分量的移位Poisson极限

固定原修订 37c3c1b29ead8fc126872ee508b73188422f7a03；定理14.2原49–62、锚 h-460f0d7430e59093，练习14.4原88–92、配答899–908、锚 h-9bad6c3df01acc91。两项独立源对象完整 proved。

| 真义务 | Lean |
| --- | --- |
| 实际临界幂尾卷积、真实图归一化逐项极限 | forestCriticalConvolution_bounds, forestNormalizedTerm_limit |
| 真阶乘型支配与实际 marked coefficient 极限 | forestNormalizedTerm_bound, forestNormalizedTerm_tsum, forestMarkedCoeff_limit |
| 真实际一阶图矩和真实指数矩级数 | weightedForestMomentSum, weightedForestMomentCoeff_limit, forestExpSeries_first, forestExpSeries_shifted_first |
| 真实总图权和渐近式，真实均匀图总数 | weightedForestTotal_asymptotic, uniformForestTotal_count, uniformForestTotal_asymptotic |
| 实际有限图 PMF、真实组件数推前、真点概率 | weightedForestGraphPMF, weightedForestGraphPMF_real, weightedForestKPMF, weightedForestKPMF_real, weightedForestKPMF_normalized |
| 真实移位Poisson PMF 和点极限 | weightedForestShiftedPoisson, weightedForestShiftedPoisson_succ, weightedForestKPMF_pointwise |
| 全计数空间真实L1和实际测度事件一致收敛 | weightedForest_distribution_L1, weightedForest_event_error, weightedForest_event_limit, uniformForest_distribution_L1 |
| 真实均匀图概率、实际图期望及真实积分 | uniformForestGraphPMF_real, weightedForestMean, weightedForestMean_integral, weightedForestMean_limit, uniformForestMean_limit |

两种情形共用真正有限图与一般加权证明；两原编号对象分别统计一次，复用声明及14.3上下文不另计。
