# 原习题13.4：实际总占位偏移条件联合高斯极限

固定原修订 37c3c1b29ead8fc126872ee508b73188422f7a03；原98–102、配答847–857，稳定锚 h-713a1dfbe1bd851f。状态 proved；原第13章最后一题。

| 真义务 | Lean 证据 |
| --- | --- |
| 真实均匀独立带编号字与占位纤维、条件同律 | shiftedUniformWordPMF_real, shiftedUniformWordPMF_independent_mass, shiftedWordOccupancyPMF_eq_mass, shiftedWordOccupancyPMF_conditioned, shiftedWordMarkedProbability_actual |
| 真实总数变动后的精确 Fourier 比值及相位 | shiftedScaledFourier_eq_unscaled, shiftedConditionalChar_ratio, shiftedScaledFourierIntegrand_pointwise |
| 真原高斯支配可积与实际 DCT | shiftedScaledFourierIntegrand_norm, shiftedScaledFourier_integral_limit |
| 真实完成平方与 Fourier Gaussian 正分母、比值极限 | shiftedGaussian_completion, centeredGaussianFourier_exact, shiftedGaussianFourier_positive_denominator, shiftedConditionalChar_limit |
| 真多元Gaussian移均值、同协方差、叶数负方向 | shiftedMarkGaussian_mean, shiftedMarkGaussian_covariance, shiftedLeaf_mean_direction |
| 真整数总数最终合法与原主联合CLT | shiftedPaperTotal_eventual_positive, shiftedPaperTotal_eventual_eq, shiftedPaperTotal_scaling, shiftedWordMarked_gaussian_limit, shiftedPaperTotal_conditional_joint_CLT |

复用第68/69批经验证的真实条件占位及一般 Fourier 比值、实际单盒特征函数 Taylor/幂极限和全区高斯上界。新证明实际偏移相位与复 Gaussian Fourier 积分，不从无偏移 CLT 直接猜测均值。原整数序列充分大时合法的精确证明保证有限初始截断无影响。固定 Lean4.29.1/Mathlib5e932f97，完整来源、配答、公理精确索引。
