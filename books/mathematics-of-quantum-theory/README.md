# 量子理论的数学基础

先讨论两维抽象概率模型，要求复数和线性代数的内积、概率初步。

当前版本为扩写中的阶段稿。

## 正文

1. [复向量状态与正交测量](01_complex_states_and_orthogonal_measurements.md)
2. [自伴矩阵与测量均值](02_self_adjoint_operators_and_expectation.md)
3. [幺正演化与矩阵指数](03_unitary_evolution_and_matrix_exponentials.md)
4. [密度算符与混合态](04_finite_dimensional_density_operators.md)
5. [复合系统与约化密度算符](05_bipartite_reduced_density_matrices.md)
6. [不互相正交的测量结果，怎样分到总概率一](06_povms_and_naimark_dilation.md)
7. [对单独系统是正的，和别的系统放在一起还会是正的吗](07_completely_positive_maps_and_choi.md)
8. [实现同一个通道，最少需要多大的环境](08_minimal_stinespring_dilation_and_complements.md)
9. [一步很短的量子演化，怎样保证长时间仍是通道](09_finite_quantum_semigroups_and_lindblad_generators.md)

10. [开放系统留下什么：满秩不变态与可观测量代数](10_faithful_stationarity_and_fixed_observable_algebras.md)
11. [占据数跟着跳跃走，相干项另有衰减速度](11_population_chains_and_coherence_decay.md)
12. [同一条主方程怎样拆成带时间的跳跃记录](12_quantum_jump_trajectory_expansion.md)
13. [给每次事件设一个计数器，怎样读出均值与方差](13_tilted_generators_and_counting_correlations.md)
14. [给混态添上环境，两种状态最多能重合多少](14_purification_and_maximal_overlap.md)
15. [从测量的概率差读出迹距离](15_trace_distance_and_fidelity_bounds.md)
16. [Choi 支撑面和量子通道的极端点](16_choi_support_faces_and_extreme_channels.md)
17. [量子位的幺正混合和高维反对称反例](17_unital_qubit_channels_and_antisymmetric_examples.md)
18. [矩阵的相对熵为何非负，平衡态为何唯一](18_relative_entropy_gibbs_variation_and_subadditivity.md)
19. [丢掉一个因子为什么不会增加相对熵](19_joint_convexity_data_processing_and_strong_subadditivity.md)
20. [投影测量熵不确定性及互无偏基](20_projective_entropy_uncertainty_and_mutually_unbiased_bases.md)
21. [含量子旁信息的条件熵不确定性](21_conditional_entropy_uncertainty_with_quantum_side_information.md)
22. [只在一个因子上转置，能看出哪些纠缠](22_partial_transpose_and_pure_state_negativity.md)
23. [三组配对相关值，怎样围出一只可分态的八面体](23_bell_diagonal_separability_and_pauli_octahedron.md)
24. [四个相关值合起来，怎会越过经典的二却过不了两倍根号二](24_chsh_local_bound_and_tsirelson_operator_square.md)
25. [拿到一个两比特态，哪四个测量方向最能拉开经典界](25_two_qubit_chsh_correlation_singular_values_and_noise_threshold.md)
26. [量子态不能先读一遍再修，怎样只知道错在哪里](26_quantum_error_correction_knill_laflamme_and_syndromes.md)
27. [一个部件整个丢了，剩下的部件还存着完整的量子态吗](27_known_erasure_reference_decoupling_and_quantum_singleton_bound.md)
28. [振幅阻尼通道及其可降级阈值](28_qubit_amplitude_damping_and_degradability.md)
29. [相干信息、无辅助量子容量与阻尼阈值](29_amplitude_damping_coherent_information_and_capacity_threshold.md)
30. [第三十章　离散能级连上长链之后，为什么有时仍然留得住一点激发](30_discrete_state_chain_resolvent_and_bound_threshold.md)
31. [第三十一章　刚开始不按指数下降，很久之后为什么仍然不按指数下降](31_unitary_survival_band_edge_and_threshold_decay.md)
32. [一维 Dirac 界面为什么会留住一个零能态](32_one_dimensional_dirac_mass_wall_chiral_zero_mode_and_index.md)
33. [质量墙变宽时，零模之外还会出现多少对束缚态](33_dirac_tanh_wall_partner_potentials_and_bound_spectrum.md)
34. [第三十四章　一维量子谐振子为什么有一列完整的离散能级](34_harmonic_oscillator_hermite_basis_and_self_adjoint_spectrum.md)
35. [第三十五章　量子振子的波包可以转一圈回来，为什么宽度不总是圆形](35_coherent_gaussian_states_and_covariance_rotation.md)
36. [第三十六章　单模高斯混合态的协方差为何足以给出纯度与熵](36_one_mode_gaussian_density_kernel_and_thermal_spectrum.md)
37. [第三十七章　两个连续坐标组成的纯高斯态，为何单独看一边会得到热谱](37_two_mode_pure_gaussian_schmidt_and_reduced_entropy.md)

38. [第三十八章　固定 Hermitian 矩阵的谱，基底改变能产生哪些对角元](38_hermitian_diagonals_and_schur_horn_majorization.md)
39. [第三十九章　酉共轭的凸混合、谱主序与凸函数的迹不等式](39_unitary_orbit_convex_hull_and_convex_trace_inequalities.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与线性代数的复内积及谱分解、泛函分析、Lie 理论和概率相互接续。

第六章从广义测量的概率走到辅助扩张，第七章从完全正性得到有限量子通道的矩阵表示。第八章核对实现通道所需的最小环境与两个边缘输出；第九章找出有限维连续量子半群的生成元。后续可转入无限维 Hilbert 空间、无界算子与谱理论。

第十章在满秩不变态下刻画半群的固定代数，第十一章分别计算经典占据与非对角相干的弛豫，并比较它们的速度。

第十四章刻画混态纯化的全部环境自由度和最大重叠；第十五章用效应算子和两类迹范数估计比较迹距离与保真度。

第二十章用相对熵数据处理证明投影测量熵界及互无偏基取等情形；第二十一章证明含量子旁信息的条件熵不确定性，并比较纯纠缠与经典记录。

第二十二章从 Schmidt 分解读出纯态部分转置的负谱；第二十三章用三轴混合给出 Bell 对角态可分区域的精确判定。

第二十四章从条件局部模型与算符平方得到 CHSH 的两个界；第二十五章用两比特相关矩阵给出最优方向、退化测量约定与纠缠和违反阈值的区别。

第二十六章把有限维通道的精确恢复化成可检查的码空间矩阵条件；第二十七章用部分迹和熵证明已知擦除的逻辑维数界，并构造四比特取等例子。

第二十八章从单激发等距嵌入推导振幅阻尼的互补通道与降级阈值；第二十九章用相干信息证明无辅助量子容量的单次公式，并求衰减临界点左侧的容量斜率。

第三十章求离散态连接半无限链的谱测度、带边阈值与束缚权重；第三十一章从幺正谱积分推出短时二次律、两类带边长尾与残余概率。

第三十二章证明一维 Dirac 质量符号与手征零模、Fredholm 指标；第三十三章由伙伴势递降穷尽双曲正切界面的开隙谱并计算附加态到达带边的尺度。

第三十四章建立一维谐振子的 Hermite 完备基、自伴谱与微分算子图核心；第三十五章构造相干态，从位置动量的行列式不确定性等号刻画高斯态，证明谐振演化中的协方差精确旋转。

第三十六章构造单模 Gaussian 密度核，证明协方差行列式控制正性、热谱、纯度及熵；第三十七章用热核得到双模纯 Gaussian 的 Schmidt 展开及约化谱、偏转置迹范数与跨系统二次矩相关。

第三十八章用投影迹、二维旋转与正交补压缩归纳证明 Schur–Horn 对角元主序定理；第三十九章以有限相位平均刻画酉轨道凸包，再从阈值和的极值表示推出凸函数谱和比较与严格凸等号。
