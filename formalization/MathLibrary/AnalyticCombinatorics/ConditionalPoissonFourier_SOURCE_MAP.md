# 原定理13.1：真实条件 Poisson 联合 CLT

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，原定理26–68、上下文第7–16与20–24行，稳定锚 h-14e3f2957a5bfbc0。状态 proved，录为原对象一次；替代历史 partial h-2c455ec46b24a754。

| 真实义务 | Lean 证据 |
| --- | --- |
| 真单盒 Poisson 一、二矩与标记协方差 | boxPoissonFirst_tsum, boxPoissonSecond_tsum, oneBoxLinearCentered_mean, oneBoxLinearCentered_second, oneBoxSigma_quadratic |
| 正定性 | oneBoxMarkSigma_eq_residual, oneBoxMarkSigma_pos, markSigmaMatrix_posDef |
| 真整数 Fourier 选择子，独立 Poisson 联合相位、可数和/真实积分换序 | integerFourierSelector, poissonPhase_product_tsum, unscaledConditionalFourier_tsum, unscaledConditionalFourier_integral |
| 真归一化条件特征函数与分母正 | conditionalOccupancyChar_ratio, unscaledConditionalFourier_denominator, unscaledConditionalFourier_denominator_ne_zero, conditionalOccupancyChar_scaled_ratio |
| 真 characteristic Taylor、幂极限与全积分区支配 | oneBoxPhi_taylor, oneBoxPhi_scaled_pow_limit, oneBoxPhi_norm_gap, oneBoxPhi_gaussian_power_bound, scaledFourierIntegrand_norm |
| 真实 Lebesgue DCT、高斯积分、比值极限 | scaledFourier_integral_limit, gaussian_completion_integral, scaledFourier_ratio_limit, conditionalOccupancyChar_limit |
| 完整实际树的真实多维 Gaussian 弱收敛 | jointTreeMass_full_eq_conditioned, markedTreeProbability_char, centeredMarkGaussian_char, markedTree_joint_gaussian_limit |
| 固定 r 真实均值概率与定量误差 | markedTypeMean_exact, markedVertexProbability_bigO, markedTypeMean_scaled_error_bound, markedTypeMean_scaled_error_limit |
| 真 E N_r 中心替换与完整主定理 | trueCenteredMarkedTree_joint_gaussian_limit, markedTree_conditional_joint_CLT |

真实数学方法：使用更强的二阶小 o Taylor（仅需二阶矩），与原书(13.4)严格相同；对两个相邻未标记值采取复相位二项范数与补集质量三角界，严格推出同一余弦缺口及一致高斯支配。其余均为原书实际积分/概率/弱收敛。固定 Lean4.29.1/Mathlib5e932f97；源及标准公理完整索引。
