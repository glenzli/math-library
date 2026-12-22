# 多元统计

本书从具体例子进入多元统计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [多元统计的对象与第一个例子](01_introduction_to_multivariate_statistics.md)
2. [分块高斯的条件协方差](02_gaussian_conditional_covariance.md)
3. [数据点云里的主轴为何是最大投影方差方向](03_principal_components_sample.md)
4. [正态样本的均值和散布为什么独立](04_gaussian_sample_mean_and_wishart.md)
5. [Hotelling 检验与均值的置信椭球](05_hotelling_and_confidence_ellipsoids.md)
6. [两组平均读数不同，怎样比较整组差值](06_two_sample_hotelling.md)
7. [新观测更像哪组：线性与二次判别](07_gaussian_discriminant_analysis.md)
8. [两组读数各取一条轴，怎样找到最相关的一对](08_population_canonical_correlation.md)
9. [样本典型相关为什么容易冒出一个满分](09_sample_cca_and_ridge_regularization.md)
10. [每个方向的方差都估得好，整张协方差才算估得好](10_covariance_operator_norm_and_ridge.md)
11. [把样本协方差往一张简单矩阵拉，能少犯多少错](11_linear_covariance_shrinkage_risk.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六、七章分别处理两样本均值比较和高斯判别分析。第八章由双白化得到总体典型相关，第九章区分样本空间强制满分和岭估计，给固定维数下的一致性。第十章用高斯尾界与球面网给出协方差算子误差，第十一章区分线性收缩的理想权重、迹估计和独立验证。更精细的高维谱行为仍可另行发展。
