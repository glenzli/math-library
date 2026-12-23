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
