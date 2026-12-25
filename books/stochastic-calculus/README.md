# 随机微积分

本书从具体例子进入随机微积分，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

第一至八章从布朗增量构造 Itô 积分、连续版本和停止规则。要读任意连续局部鞅的时间变换，可在第八章后先接读[第五十四章](54_continuous_local_martingale_bracket_and_ito_formula.md)：它从平方增量构造括号，再证明一般的积分和 Itô 公式。随后[第二十二章](22_continuous_martingale_quadratic_variation_clock.md)才把括号当成新时钟。

## 正文

1. [简单被积过程与 Itô 等距](01_introduction_to_stochastic_calculus.md)
2. [为什么平方增量的总和没有消失](02_brownian_quadratic_variation.md)
3. [把阶梯过程逼近到极限还剩下哪些性质](03_ito_integral_l2_completion.md)
4. [两个随机积分之间怎样计算协方差](04_ito_isometry_weighted_covariation.md)
5. [多项式的伊藤公式](05_ito_formula_polynomial.md)
6. [连续的 Itô 积分与二次变差](06_continuous_ito_integral_and_quadratic_variation.md)
7. [连续 Itô 过程的伊藤公式](07_ito_formula_for_continuous_ito_processes.md)
8. [先在安全界内计算：停时、局部积分与局部鞅](08_stopped_integrals_local_martingales.md)
9. [给定同一团噪声，随机微分方程有几个解](09_lipschitz_stochastic_differential_equations.md)
10. [局部解、爆炸与 Lyapunov 界](10_local_sde_and_lyapunov_nonexplosion.md)
11. [有界 Girsanov 换测度](11_bounded_girsanov_change_of_measure.md)
12. [从极短时间的平均读出扩散生成元](12_diffusion_semigroup_and_generator.md)
13. [路径中途扣掉的权重如何进入微分方程](13_feynman_kac_and_exit_value.md)
14. [布朗路径在一个点不逗留，局部时又在数什么](14_brownian_local_time_and_tanaka.md)
15. [布朗路径遇到边界，最小的推动是多少](15_skorokhod_reflection_and_neumann_boundary.md)
16. [警报是一跳一跳来的，怎样扣掉它的平均节拍](16_compensated_poisson_stochastic_integrals.md)
17. [路径一跳跨过一段，伊藤公式还能只算导数吗](17_finite_jump_ito_formula_and_generators.md)
18. [把小跳累积到无穷多次，路径为何仍然存在](18_infinite_activity_levy_ito_construction.md)
19. [幂律小跳叠起来，时间和大小如何一起缩放](19_symmetric_stable_scaling_and_jump_variation.md)
20. [跳跃多到无法逐个列出，怎样给伊藤公式结账](20_levy_ito_formula_and_compensated_generator.md)
21. [幂律跳跃怎样变成分数阶的热方程](21_stable_generator_and_fractional_heat.md)
22. [按累计波动而不是秒数，给连续鞅换一只钟](22_continuous_martingale_quadratic_variation_clock.md)
23. [局部时走一格，现实中要等多久](23_inverse_brownian_local_time_and_stable_subordinator.md)
24. [挪动整条布朗路径，怎样给终值求导](24_malliavin_derivative_and_gaussian_duality.md)
25. [终值可以依赖未来，为什么积分系数不用未来](25_clark_ocone_adapted_gradient_representation.md)
26. [布朗运动在正半轴待多久：两只时钟给出的反正弦律](26_brownian_positive_occupation_and_arcsine_law.md)
27. [把布朗桥转一个圈：占据时间等于随机秩](27_brownian_bridge_cyclic_ranks_and_occupation.md)
28. [多维布朗运动的半径、平方半径与零边界](28_bessel_radii_squared_diffusions_and_boundary.md)
29. [三维 Bessel 半径为何是长期保持正值的布朗路径](29_bes3_doob_transform_and_positive_conditioning.md)
30. [随机欧拉法怎样沿同一条布朗路径逼近](30_euler_maruyama_strong_error_and_sharpness.md)
31. [补上平方增量以后，为什么还可能缺一块面积](31_scalar_milstein_and_missing_levy_area.md)
32. [有反射边界的扩散，怎样直接求平衡密度和时间平均](32_reflected_diffusion_invariant_density_and_neumann_poisson.md)
33. [反射扩散的时间平均怎样波动，边界推动又有多快](33_reflected_diffusion_occupation_clt_and_regulator_rates.md)
34. [第三十四章　给整条布朗路径加一个趋势，什么时候只是重新称重](34_deterministic_brownian_shifts_and_energy_singularity.md)
35. [第三十五章　指定布朗路径的终点，为什么每个前缀都可重新称重而整条不行](35_brownian_bridge_prefix_density_and_endpoint_singularity.md)
36. [函数没有导数，扩散为什么还能给出初值的变化率](36_diffusion_initial_derivatives_by_path_steering.md)
37. [有些坐标没有直接噪声，扩散仍能沿哪些方向变平滑](37_linear_gaussian_diffusion_gramian_and_sharp_smoothing.md)
38. [第三十八章　两个端点都在界内，布朗路径中间越界的概率是多少](38_brownian_bridge_barrier_reflection_and_killed_kernels.md)
39. [第三十九章　只有一串离散读数，怎样精确补回漏看的越界](39_bridge_grid_crossing_and_conditional_simulation.md)
40. [第四十章　单条模拟轨迹有误差，为什么平均读数可能更准](40_euler_weak_error_generator_and_semigroup_telescope.md)
41. [第四十一章　让数值过程跑很久，平稳方差会不会也跟着对](41_ou_time_discretization_invariant_bias_and_trapezoid.md)
42. [第四十二章　用折线逼近布朗运动，普通微分方程会选中哪个随机方程](42_scalar_smooth_approximation_and_stratonovich_correction.md)
43. [第四十三章　两条噪声路径看起来一样，为什么记下的面积会不同](43_planar_loops_and_iterated_area_corrections.md)
44. [第四十四章　看着一段没碰零的布朗路径，前后两个零点在哪里](44_brownian_straddling_zero_times_via_excursion_gaps.md)
45. [第四十五章　只知道最后零点，与知道前后零点，看到的高度不同](45_brownian_excursion_observed_height_and_two_sided_bridge.md)
46. [第四十六章　在零点偏向一侧，怎样修改布朗运动而不改它的距离](46_skew_brownian_excursion_signs_and_interface_kernel.md)
47. [第四十七章　每次游程偏向正侧，整段占用比例就接近这个概率吗](47_skew_brownian_occupation_and_generalized_arcsine.md)
48. [从零出发却在一段时间里保持正值](48_brownian_meander_and_endpoint_change_of_measure.md)
49. [给正布朗路径指定末端高度，为什么能用三维桥来抽样](49_meander_endpoint_bridges_and_excursion_limits.md)
50. [第五十章　平面布朗路绕过多少有向面积：从随机积分到双曲余弦](50_levy_planar_area_radial_transform_and_endpoint_kernel.md)
51. [第五十一章　只知道布朗路的终点，怎样补出它没有记录的面积](51_brownian_bridge_area_and_independent_series_simulation.md)
52. [第五十二章　轨道不在零点等一整段，却能在那里花掉正时间](52_sticky_brownian_local_time_clock_and_interface.md)
53. [第五十三章　把钟停在一个随机时刻，能否真的捉到零点](53_sticky_brownian_resolvent_and_zero_atom.md)
54. [第五十四章　一般连续鞅，怎样按二次变差积分](54_continuous_local_martingale_bracket_and_ito_formula.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第八章把确定时域上的 Itô 积分推广到停时局部化，并区分局部鞅与真鞅。第九章用 Picard 迭代构造全局 Lipschitz 的随机微分方程，通过 OU 模型连到离散时间序列。第十章把有界区间内的解拼成最大局部解，再用 Lyapunov 界排除爆炸。第十一章在固定时域内用指数鞅换测度，并验证改写后的噪声仍是布朗运动。第十二章在有界一致连续函数上构造转移半群，再由伊藤公式读出扩散生成元。第十三章用路径折扣与首次出界验证终值、边值问题。后续可研究无界倾斜的真鞅条件和扩散生成元的完整定义域。

第十四章对布朗折角使用平滑伊藤公式，给出局部时、Tanaka 公式与占据密度；第十五章构造半轴反射、辨别原驱动和反射推力，并从路径解释 Neumann 边界。

第十六章建立有限活动的补偿 Poisson 随机积分、等距与两种括号；第十七章由停时之间的连续 Itô 公式推出有限跳跃公式，比较原跳与补偿漂移并给出非局部生成元。

第十八章以平方预算控制补偿小跳截断，构造给定 Lévy 数据的路径并求特征指数。第十九章算出对称稳定过程的时间尺度、终点矩门槛和有限变差分界。

第二十章从有限跳跃截断严证无限活动 Lévy 的 Itô 公式、强生成元及补偿阈值换算。第二十一章从对称跳型读出分数 Laplace 符号、稳定密度和分数热方程的指定类唯一性。

第二十二章以二次变差的右反时间和有界指数鞅证明连续鞅的布朗表示，区分随机时钟与独立时钟。第二十三章将布朗逆局部时化成首达时，证明独立增量并从 Poisson 跳和读出稳定指数及矩阈值。

第二十四章从确定的布朗方向构造 Malliavin 导数，用高斯分部积分证明可闭并给路径平方积分与指标反例。第二十五章由条件热积分推导 Clark–Ocone 的适应投影和方差公式，区分路径导数与一般平方可积鞅表示。

第二十六章拼接两侧带罚率的常微分方程，得指数观察时钟下独立的两个 Gamma 时间，并推出固定时长反正弦律。第二十七章用布朗桥循环不变性证明占据比例均匀，给出有限环的平手反例，并区分峰值时刻、峰高和振幅。

第二十八、二十九章用多维布朗半径构造整数维 Bessel 过程，利用调和环域计算撞击和零边界，再由杀死热核、径向密度与条件概率精确连接三维半径和长期保持正值的一维布朗运动。

第三十章用同一布朗驱动的插值、二阶最大估计和 Gronwall 证明 Euler–Maruyama 强半阶，并给精确锐例。第三十一章以局部条件均值和方差证明标量 Milstein 强一阶，再用双布朗积分的条件投影给仅看网格增量的信息下界。

第三十二章求正则区间反射扩散的零通量密度及Neumann Poisson方程，并由实际占据误差论证唯一不变分布。第三十三章由鞅时钟求任意初值的时间平均CLT、显式渐近方差/协方差和两端推动的长期增长率。

第三十四章以二进网格能量、有限增量似然和几乎必然分离证明布朗确定平移的平方可积导数判据。第三十五章证布朗桥的热核前缀密度、桥漂移与终点处失去等价。

第三十六章通过同终点路径的 Girsanov 权重为有界读数估计初值梯度；第三十七章用线性末端协方差与最小能量刻画退化噪声的尖锐方向性平滑。

第三十八章用反射推导给定布朗桥端点后的单边越界公式和双边镜像热核。第三十九章证明条件桥段独立，将多网格的连续越界化为概率乘积，并检查无偏模拟、最先越界段和条件方差改善。

第四十章以局部生成元展开与不交换的半群望远镜求和证明弱一阶；第四十一章在 OU 的精确线性递推中比较显式 Euler 稳态偏差、梯形漂移的时间协方差与平稳方差外推。

第四十二章以标量坐标变换证明折线逼近的 Stratonovich 修正；第四十三章用平面小回路证明驱动坐标一致收敛仍可能产生不同的迭代积分漂移。

第四十四章利用逆局部时的跨时刻跳导出布朗最后与下一零点的联合密度；第四十五章以半线边界通量区分单侧零点条件的 Rayleigh 高度和双侧条件的 Maxwell 高度。

第四十六章给反射游程独立赋号，证明偏斜布朗热核、Markov 性和界面斜率条件。第四十七章由指数观察窗与半柯西变换推导偏斜占用时间的广义反正弦律。

第四十八章以 Imhof 端点权重构造有限时域的 Brownian meander，并证明路径弱收敛、入口核和时变漂移。第四十九章给终端高度下的三维桥耦合、正游程与高终点极限，并区分条件和无条件平方相关。

第五十章用径向 Itô 鞅求平面 Lévy 面积的联合变换和加权终点核。第五十一章推出固定终点下的面积律、独立随机级数与均方截断误差，解释离散步长未观测到的面积。

第五十二章以局部时变换证明粘性布朗运动的实际占用与接口条件，并计算出界时间。第五十三章由折扣鞅求带原子的对称预解核，再经半群连续性与 Laplace 反演确定固定时刻点质量。
