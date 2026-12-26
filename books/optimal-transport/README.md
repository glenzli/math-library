# 最优传输

先处理一个可完全计算的例子，再建立最优传输的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [有限空间的传输计划与边缘分布](01_optimal_transport_foundations.md)
2. [直线上有限分布的单调搬运](02_transport_on_the_real_line.md)
3. [两次最优搬运能否拼成一次搬运](03_finite_transport_gluing_metric.md)
4. [搬运方案中哪几条路线能交换来省钱](04_finite_transport_cyclic_exchange.md)
5. [运输问题的双势函数](05_finite_kantorovich_dual.md)
6. [把连续搬运压成有限张表，再搬回来](06_compact_transport_quantization_and_duality.md)
7. [Wasserstein 距离怎样读出弱收敛](07_wasserstein_distance_and_weak_convergence.md)
8. [实线上的概率质量如何按分位数配对](08_real_line_quantiles_and_wp.md)
9. [很少的质量跑得很远，为什么还能挡住收敛](09_wp_weak_convergence_and_moment_tails.md)
10. [位移插值与 Wasserstein 测地线](10_displacement_interpolation_and_wasserstein_geodesics.md)
11. [一维 Wasserstein 重心与中位律](11_one_dimensional_wasserstein_barycenters.md)
12. [用样本搬运分布，实线上的误差缩得有多快](12_empirical_w1_on_the_real_line.md)
13. [高维样本点很稀，分层搬运能补到什么程度](13_dyadic_empirical_transport_rates.md)
14. [最便宜的搬运有很多种，为什么加一点熵便只剩一张表](14_entropic_transport_dual_and_regularization_bias.md)
15. [反复校准两边重量，什么时候才真的得到一张运输表](15_sinkhorn_scaling_and_feasible_rounding.md)
16. [循环单调支集、凸势与 Brenier 映射](16_cyclically_monotone_support_and_brenier_maps.md)
17. [高斯之间的二次最优搬运、距离与协方差测地线](17_gaussian_quadratic_transport_and_bures_geodesics.md)
18. [把搬运展开成一段时间，最小动能从哪里来](18_lagrangian_transport_action_and_velocity_fields.md)
19. [只做一次熵最小化，高斯云会扩散多远](19_gaussian_entropy_steps_and_heat_flow_limits.md)
20. [图上运输、最小边通量与树切割](20_graph_transport_and_tree_cut_fluxes.md)
21. [有限环与圆周的中位数运输公式](21_cycle_and_circle_transport_by_weighted_median.md)
22. [熵和自由能的位移凸性](22_displacement_convexity_of_entropy_and_free_energy.md)
23. [正则输运的 HWI、对数 Sobolev 与输运熵不等式](23_smooth_hwi_transport_entropy_and_log_sobolev.md)
24. [实线上的凸序：从折线测试到积分分位数](24_convex_order_hinge_tests_and_integrated_quantiles.md)
25. [有限鞅输运：凸序怎样变成保持条件均值的耦合](25_finite_martingale_transport_and_convex_envelope_separation.md)
26. [只给开始和结束的分布，怎样最少改动一整条随机演化](26_finite_schrodinger_bridge_entropy_chain_rule.md)
27. [端点只乘两份权重，中间每一步怎样重新分配概率](27_bridge_forward_backward_messages_and_markov_dynamics.md)

28. [第二十八章　不断交替归一两个边际，为什么在严格正的核上会有几何收敛速度](28_positive_kernel_projective_contraction_and_sinkhorn_rates.md)
29. [第二十九章　不知道精确端点权时，怎样凭两轮迭代给出整个最优桥的误差证书](29_projective_residual_certificates_for_entropic_bridges.md)

30. [第三十章　几份有限支撑的分布怎样在高维取 Wasserstein 重心](30_finite_quadratic_barycenters_and_multimarginal_couplings.md)
31. [第三十一章　有限重心如何给出精确对偶证书，并从最优标签组读出不分裂与距离约束](31_barycenter_dual_certificates_and_support_exchange.md)

32. [第三十二章　连续源要送到有限个点，为什么只需调整一组 Laguerre 权重](32_semidiscrete_quadratic_transport_laguerre_dual_weights.md)
33. [第三十三章　质量没配齐时怎样认证代价缺口，一维 Laguerre 权重又怎样精确求出](33_semidiscrete_mass_residual_certificates_and_interval_hessian.md)

34. [第三十四章　当运输不再看平均代价而是看最大位移：无穷阶 Wasserstein 距离](34_infinity_wasserstein_limit_and_quantile_formula.md)
35. [第三十五章　有限瓶颈运输的可行阈值，怎样由加权 Hall 条件完整刻画](35_finite_bottleneck_transport_and_weighted_hall_criterion.md)

36. [第三十六章　一般度量空间里的闭邻域质量判据](36_infinity_transport_closed_neighborhood_hall.md)
37. [第三十七章　无穷阶 Wasserstein 的完备性、直线插值与不同拓扑](37_infinity_wasserstein_completeness_and_geodesic.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

本书已覆盖的主线及后续延伸：

1. Kantorovich 对偶：从有限表到紧空间连续费用（第五、六章）。
2. 一维单调耦合：从离散原子到一般分位数的 Wasserstein 公式（第二、八章）。
3. Wasserstein 几何：紧空间的距离与弱拓扑（第七章）；实线上非紧情形还需要按阶控制尾矩（第九章）。
4. 位移插值：欧氏空间恒速测地线、一维二次重心及一次距离的中位律（第十、十一章）。

5. 经验律的速率：实线上的尾部条件与布朗桥面积、立方体上的分层误差及均匀体积的有限支撑下界（第十二、十三章）。

6. 计算有限运输表：熵正则的偏差和对偶证书，交替边际缩放的收敛与可行舍入（第十四、十五章）。

第十八章证明路径计划的最小动能并从最优线段构造弱速度场；第十九章在全体候选上求解高斯熵步并核对热流极限。

第二十章将图上的距离运输化为边通量并用切边求树上精确距离；第二十一章以有限环的加权中位数推到连续圆周，构造同值的 Lipschitz 势。

第二十二章沿正则位移测地线用行列式计算熵的曲率，并推出自由能的强凸性；第二十三章从相对熵的切向下界统一导出正则类的 HWI、对数 Sobolev 与输运熵界。

第二十六章将有限 Schrödinger 桥精确降为端点相对熵耦合；第二十七章用前后向消息恢复中间分布、Markov 转移与动态熵账。

第二十八章由概率似然比和严格正核交叉比证明 Hilbert 射影收缩、Sinkhorn 唯一射影固定点及几何速度；第二十九章把相邻校准权的后验残差转成端点耦合、路径律、全部中间边际和条件转移的 TV 与相对熵误差证书。

第三十章以加权方差分解和公共位置条件拼接精确化有限输入的高维二次 Wasserstein 重心为多边缘耦合，证明所有重心的有限候选支撑及稀疏最优解界；第三十一章给全表多势对偶证书、最优支撑的强部分坐标交换条件、重心至各输入的不分裂 Lipschitz 最优映射及非紧组质量后验界。

第三十二章由有限权重弱对偶、严格比较超平面、梯度质量残差和零和权重强制有界证明半离散二次传输 Laguerre 最优分配、耦合及连通支撑上的权重唯一性；第三十三章构造精确边缘质量修补、独立代价缺口上界及一维分位数权重差分和带权路径 Hessian，证明局部权重误差证书。

第三十四章在 Polish 空间建立无穷阶 Wasserstein 扩展度量、有限最优耦合存在性、有限阶极限及实直线分位/分布夹逼；第三十五章以有限实容量最大流最小割证明加权 Hall 瓶颈运输判据，等质量的交替路径完全匹配及阈值有限性。

第三十六章用紧集有限分割和耦合弱极限证明一般完整可分度量空间的闭邻域质量充要判据；第三十七章证明无穷阶有限距离分支完备、欧氏凸域中的常速测地线，以及 Hausdorff 下界和与弱拓扑的区别。
