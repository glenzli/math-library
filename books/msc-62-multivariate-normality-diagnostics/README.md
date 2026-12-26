# 多元正态性诊断

多路观测的各坐标即使分别看起来正态，联合形状仍可能不同。本书用 Mardia 的两项指标汇总白化后的混合三阶矩与平方半径的波动，再用标准正态模拟为样本指标校准有限样本的检验水平。这个专题属于 MSC2020 62H15。[MSC2020 分类，第 166 页](https://msc2020.org/MSC_2020.pdf#page=166)

## 先修

需要协方差、正定矩阵和多元高斯的线性变换。多元统计教材介绍正态样本的均值和散布。统计假设检验教材分别提供单变量重拟合校准以及一般有限模拟秩的背景。

[多元正态样本的均值和散布](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/multivariate-statistics/04_gaussian_sample_mean_and_wishart.md) · [单变量正态的重拟合校准](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/statistical-hypothesis-testing/27_fitted_normal_projected_bridge_and_monte_carlo.md) · [独立模拟及有限秩](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/statistical-hypothesis-testing/40_exact_conditional_randomization_and_monte_carlo_ranks.md)

## 已写正文

1. [协方差标准化后还剩什么](01_mardia_population_moments.md)。推导三阶矩的平方和、高斯峰度基准和与高斯同指标的有限支撑反例。
2. [拟合白化后怎样给一次检验排名](02_affine_sample_scores_and_simulated_ranks.md)。证明样本仿射不变、最小满秩样本的退化和独立模拟中保守及随机的有限秩规则。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　有针对性的非正态备择 | 构造偏斜、重尾和边缘正态而联合非正态的对照，比较不同预定统计量的检验概率。 |
| 04　从矩指标到分布距离 | 研究投影和特征函数怎样提供超出有限个总体矩的信息，并保留可验证的模拟校准。 |
| 05　高维或近奇异的样本 | 分析白化秩条件，研究用降维或正则化处理时还保留哪些变换性质。 |

两项总体指标见 Mardia 的原论文。本书用同维度、同样本量和同估计步骤的模拟重拟合，直接证明有限秩的检验水平。[Mardia，1970，Biometrika 57，519–530](https://doi.org/10.1093/biomet/57.3.519)
