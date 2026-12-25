# 空间统计

本书从具体例子进入空间统计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [未知常数均值下的最优线性插值](01_introduction_to_spatial_statistics.md)
2. [两站的差值如何反映空间相关](02_spatial_variogram.md)
3. [面平均值的波动为什么不同于点值](03_spatial_change_of_support.md)
4. [知道几个地区的平均值怎样预测另一个地区](04_areal_gaussian_linear_prediction.md)
5. [添一条观测，预测方差到底会少多少](05_kriging_incremental_update.md)
6. [方向差异与空间协方差](06_spatial_kriging_anisotropy.md)
7. [半变异函数怎样定义一个增量模型](07_conditionally_negative_variograms.md)
8. [只用半变异做克里金，并把趋势留在模型里](08_intrinsic_kriging_and_drift.md)
9. [有很多点对，不等于有很多份独立信息](09_empirical_variogram_pair_dependence.md)
10. [不要让已经拟合的趋势替你低估空间波动](10_spatial_gaussian_reml_prediction.md)
11. [留一和空间留块验证](11_spatial_cross_validation_and_block_deletion.md)
12. [高斯马尔可夫随机场与稀疏精度](12_gaussian_markov_random_fields.md)
13. [在同一条线上加密观测，究竟多知道了什么](13_spatial_infill_exponential_variation.md)
14. [两种协方差在同一段连续记录上能否分辨](14_spatial_path_equivalence_and_increasing_domain.md)
15. [一整张网格的协方差，为什么可以拆成两张小表](15_separable_grid_covariance_and_kronecker_spectrum.md)
16. [地图上缺了一块，不能把缺测当成零](16_masked_grid_prediction_and_residual_certificates.md)
17. [用白噪声驱动空间方程，平滑度从哪里出来](17_matern_spectrum_and_white_noise_equation.md)
18. [把空间方程放上网格，为什么精度只连附近的点](18_periodic_spde_grid_and_sparse_precision.md)
19. [地图上的点是扎堆，还是窗口把邻居切掉了](19_pair_correlation_k_and_translation_edges.md)
20. [相同的点对曲线，能不能来自不同的成簇方式](20_neyman_scott_clusters_beyond_pair_statistics.md)
21. [点密度的对数起伏，怎样留在点对和三点里](21_log_gaussian_cox_factorial_densities.md)
22. [看到一个点，会怎样改写周围的强度地图](22_log_gaussian_cox_palm_and_window_likelihood.md)
23. [检测点本身有偏时，怎样估整幅区域的平均值](23_preferential_spatial_sampling_and_noisy_marks.md)
24. [没有采样的位置也能提供信息：坐标和读数的联合似然](24_joint_location_mark_likelihood_and_empty_cells.md)
25. [协方差只保留近邻，预测精度会损失多少](25_covariance_tapering_and_true_prediction_risk.md)
26. [给模型和数据都加渐消，估计方程才对准真值](26_double_taper_scores_and_replicate_inference.md)
27. [同时估计行和列的协方差，交替求解为什么会收敛](27_matrix_normal_flip_flop_and_geodesic_uniqueness.md)
28. [两张小协方差表真够用吗](28_gaussian_covariance_separability_likelihood_test.md)
29. [几种空间读数一起变化，怎样保证整份协方差都合法](29_multivariate_covariance_and_linear_coregionalization.md)
30. [知道另一种空间读数，什么时候并不会改善原来的预测](30_cokriging_collocation_and_conditional_information.md)
31. [方向变异函数怎样决定协方差的椭球形状](31_geometric_anisotropy_and_directional_variograms.md)
32. [有重复空间场时，怎样估计方向矩阵并作模型检验](32_replicated_gaussian_variograms_and_anisotropy_inference.md)
33. [有序高斯条件投影与稀疏近似](33_ordered_gaussian_conditional_projection_and_kl.md)
34. [稀疏高斯预测与邻域选择的边际收益](34_sparse_gaussian_prediction_and_neighbor_selection.md)
35. [高斯诱导点的低秩协方差与剩余不确定性](35_gaussian_inducing_points_and_residual_uncertainty.md)
36. [诱导点变分似然与剩余迹界](36_gaussian_inducing_variational_bound_and_trace_gap.md)
37. [地图的高低差可以有分布，为什么整张地图还不能直接归一化](37_intrinsic_graph_gaussians_gauges_and_contrasts.md)
38. [带噪读数能否固定基准，要看它观察到了哪些方向](38_intrinsic_spatial_posteriors_and_data_anchoring.md)
39. [第三十九章　可以多测几个位置时，总信息为什么有边际递减](39_gaussian_observation_information_and_greedy_sensor_design.md)
40. [第四十章　只想知道一个量时，按当前最大收益选点可能会失灵](40_target_variance_design_suppressor_effects_and_greedy_limits.md)
41. [第四十一章　用 FFT 抽高斯空间场，怎样保证原来的协方差没变](41_exact_gaussian_grid_sampling_by_circulant_embedding.md)
42. [第四十二章　圆环里出了负频率，裁成零是不是就没事了](42_circulant_embedding_negative_modes_and_spectral_clipping.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第一章从共同均值未知时的线性无偏预测出发。重复测站或方向压缩令协方差退化时，命题 1.6 用零方差方向判断权重是否唯一，以及能否直接读出共同均值。

各章从所需先修与可检验的例子出发。

第七章在点值不必平稳时刻画可用的半变异，第八章在有未知趋势和观测误差时给出只依赖半变异的预测。第九章计算经验半变异的配对相关、有效样本量与格点一致性。第十章比较 Gaussian ML 与 REML，再给出固定形状、未知尺度时的 Student 预测。第十一章将空间留一与留块的误差化成固定协方差下的精度公式；第十二章用图上的稀疏精度读出条件独立、插值和消元。第十三章用指数协方差的相邻创新与平方增量识别局部尺度，第十四章以整条路径律的等价与奇异解释固定区域的估计限制，并与扩张区域对照。其它协方差族的尺度参数仍可讨论；第十五、十六章转向大规模网格的结构化计算。

第十五章用乘积协方差的特征基直接算似然与预测，第十六章区分缺测边缘化和条件化，证明掩膜求解的预测证书及截取逆预条件的谱界。

第十七章用白噪声方程推导 Matérn 谱、点方差和均方导数；第十八章建立周期差分网络的噪声尺度、有限邻域精度和点协方差极限。

第十九章建立点过程的点对相关与 $K$ 函数，说明平移边缘校正如何补偿可见面积、何时无法校正。第二十章拆分 Poisson 簇的同簇与异簇点对，证明相同二阶曲线可以对应不同的三点成团规律。

第二十一章用高斯指数矩得到随机强度点图的各阶产物密度，区分同窗过度离散与跨窗负联系，并解释模型内可辨识不等于任意混合的矩决定。第二十二章从条件 Poisson 公式推导多点 Palm 的高斯均值平移，区分点事件、空窗与完整地图似然。

第二十三章明确区分面积平均与优先采样的典型带标记点平均，推导无噪与高斯噪声下的强度反加权及条件方差。第二十四章给出带空网格的联合后验、强凸众数与采样强度基线的边际分数及 EM 更新。

第二十五章从局部支撑的核构造保持正定的协方差渐消，分解真实 Kriging 风险的模型与数值误差。第二十六章给出单双渐消的总体差异、双渐消的可辨条件和独立复测下的夹心方差。

第二十七章对重复观察的高斯空间网格建立可分协方差似然，证明尺度归一、正样本散布下的唯一性与交替更新收敛。第二十八章从对数协方差切空间与偏迹投影推导可分性似然比、卡方自由度和局部替代的非中心参数。

第二十九、三十章建立多变量协方差的联合半正定性、线性共区域化及滞后不对称反例；证明可分模型完整同站点协同克里金的精确抵消，并计算异站、含噪及多尺度成分时的条件方差增益。

第三十一、三十二章刻画几何各向异性的二次型形状可辨识、短滞后方向尺度及噪声限制；由独立重复高斯场的增量平方协方差推导方向距离加权估计和额外方向的卡方拟合检验。

第三十三章证明有序稀疏高斯条件因子的正定联合构造、前向 KL 投影与方差比误差；第三十四章精确分离观测和目标 KL，计算邻域预测均方与条件相关收益，并给信息互补反例及多目标联合校准。

第三十五章证明诱导点剩余分解、后验协方差的序与增点秩一公式，厘清低秩模型何时低估不确定性。第三十六章推导高斯诱导点的最佳变分似然与平均迹界，说明选点目标与单次读数的似然质量并不等同。

第三十七章用图 Laplacian 的零空间分离空间基准与对比方差；第三十八章给带噪读数锚定内禀场的精确判据，并区分改写观测与改变坐标。

第三十九章将独立噪声下的高斯观测总信息写成对数行列式，证明次模增量与等预算贪心界。第四十章比较指定目标的方差下降，给出互补观测时贪心比例趋零的反例，以及独立坐标恢复边际递减的条件。

第四十一章证明循环嵌入与 FFT 平方根抽样准确保留目标网格协方差，并计算指数核正谱；第四十二章用平方指数短嵌入反例区分核正定和镜像正定，给出延长判据与裁谱的方差误差。
