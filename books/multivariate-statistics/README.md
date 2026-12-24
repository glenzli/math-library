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
12. [数据变一点，主成分会转多远](12_principal_subspace_perturbation.md)
13. [怎样给估出来的主轴画一圈误差范围](13_fixed_dimension_pca_uncertainty.md)
14. [精度矩阵里的零，表示哪些变量不再相连](14_gaussian_precision_and_partial_correlation.md)
15. [给定一棵相关树，怎样补齐协方差并拟合数据](15_tree_gaussian_covariance_and_likelihood.md)
16. [几台仪表一起波动，能否找出同一个看不见的原因](16_gaussian_factor_identifiability_and_tetrads.md)
17. [因子没有测到，怎样在拟合中把它的波动算进去](17_gaussian_factor_posterior_and_em.md)

18. [几组读数一起比，为什么要用两个散布矩阵](18_manova_projection_and_exact_wilks_lambda.md)
19. [组别造成的差异，最强方向与总体差异一样吗](19_canonical_manova_roots_and_rank_one_hotelling.md)

20. [两组读数本来独立，样本却会凑出多大的典型相关](20_null_cca_projection_and_exact_wilks.md)
21. [最大的典型相关多大才算异常：实 Jacobi 根](21_real_jacobi_roots_and_largest_root_test.md)
22. [高斯数据缺了几列，怎样不把猜中的补值当真](22_gaussian_missing_coordinates_and_em.md)
23. [两列从不同时出现，相关性真的可以从算法里补出来吗](23_coobservation_graph_and_missing_information.md)
24. [图形 Lasso 的协方差盒与精确分块](24_graphical_lasso_duality_and_exact_blocks.md)
25. [逐列反解精度矩阵：CLIME 的误差与选边](25_clime_precision_error_and_support.md)
26. [两条主轴的强度越靠越近，还能把第一条指出来吗](26_weak_pca_direction_and_local_gap.md)
27. [谱簇整体很稳，里面的特征值却怎样裂开](27_gaussian_spectral_cluster_splitting_test.md)
28. [几支仪表一起偏，是共同因素还是每支自己的误差](28_one_factor_identification_and_tetrad_constraints.md)
29. [样本协方差的交叉乘积不可能恰好相同，偏差多大才算异常](29_tetrad_covariance_wald_and_local_alternatives.md)
30. [消去共同预测变量后，样本偏相关该与什么分布比较](30_exact_sample_partial_correlation_and_conditional_t.md)
31. [多个零相关检验为什么在环路上不再独立](31_null_correlation_forests_triangles_and_determinants.md)
32. [逆 Wishart 散布的方向枢轴与无偏精度估计](32_inverse_wishart_directional_pivots_and_mean.md)
33. [熵损失下的协方差估计与三角收缩](33_entropy_loss_and_triangular_covariance_estimators.md)
34. [只知道相互重叠的协方差子块，怎样补成一个完整高斯模型](34_gaussian_separator_conditional_independence_and_covariance_completion.md)
35. [可分解高斯图为什么只需要计算局部团的似然](35_decomposable_gaussian_clique_tree_and_exact_mle.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六、七章分别处理两样本均值比较和高斯判别分析。第八章由双白化得到总体典型相关，第九章区分样本空间强制满分和岭估计，给固定维数下的一致性。第十章用高斯尾界与球面网给出协方差算子误差，第十一章区分线性收缩的理想权重、迹估计和独立验证。

第十二章把协方差误差换成主成分投影与重构损失；第十三章给出固定维数下的高斯投影极限和二维置信区域。维数或特征值间隔也随样本量变动时，需要超过本章固定谱分析的新工具。

第十四章用高斯密度解释精度零元、偏相关与图分隔；第十五章将给定树的高斯似然拆成逐边回归，计算整张协方差、行列式以及正定估计存在的条件。

第十六章分开高斯因子的旋转不唯一性、单因子载荷辨识和四点可检验约束；第十七章由条件高斯配方求因子后验与遗漏坐标预测，再推导保留条件方差的 EM 更新。

第十八章用组内、组间正交投影建立多元方差分析，并逐列正交化推出 Wilks 统计的精确独立 Beta 乘积分布；第十九章用广义根说明不同多元摘要对方向的取舍，证明两组时与 Hotelling 检验严格对应。

第二十章从独立高斯块的投影推出典型相关的零谱、强制满分及精确 Wilks 乘积；第二十一章对两份散布作矩阵和谱的坐标变换，得到实 Jacobi 密度及有限最大根校准。

第二十二章用高斯条件协方差处理任意坐标缺失，区分可忽略的缺失机制并严证 EM 更新。第二十三章用共同观察图刻画可识别条目，再从 Louis 恒等式推出 EM 局部缺失信息率。

第二十四、二十五章把高斯精度图从总体关系落到估计：先证明图形 Lasso 在奇异样本协方差下仍可求、如何从协方差盒精确分块，再用 CLIME 的列约束把逐元素误差转成阈值选边和谱误差。

第二十六章在二维高斯局部谱间隔下精确求首轴与样本间隔联合极限，并用两点亲和度证明弱识别。第二十七章将隔离谱簇的高斯随机裂分、跨簇投影波动和迹零方向检验分离，给出局部非中心卡方。

第二十八章以三锚点识别单因子载荷，区分四指标积差、符号和专属误差方差约束。第二十九章推导不冗余锚残差的联合抽样协方差、Wald自由度与局部替代效应。

第三十、三十一章将高斯条件相关落实到有限样本的剩余空间：由旋转给出精确 Student/Beta 零分布与非中心 Student 混合的置信反演，再比较森林边上的独立性、三角依赖和整体相关矩阵行列式的独立 Beta 乘积分布。

第三十二章由Schur补与高斯旋转证明逆Wishart固定方向的精确逆卡方枢轴、置信区间、无偏修正及两种矩门槛。第三十三章由Bartlett三角分解推导协方差熵损失的最佳标量和逐列三角改进、置换平均的凸性风险以及精度目标最优标量。

第三十四章证明两高斯局部模型共享分隔组时的正定最大行列式补全、条件独立及精度拼接；第三十五章由运行交集团序列推导全局团/分隔集行列式和密度、精度显式公式及唯一高斯图最大似然估计。
