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

[习题解答](SOLUTIONS.md)

## 继续阅读

与线性代数的复内积及谱分解、泛函分析、Lie 理论和概率相互接续。

第六章从广义测量的概率走到辅助扩张，第七章从完全正性得到有限量子通道的矩阵表示。第八章核对实现通道所需的最小环境与两个边缘输出；第九章找出有限维连续量子半群的生成元。后续可转入无限维 Hilbert 空间、无界算子与谱理论。

第十章在满秩不变态下刻画半群的固定代数，第十一章分别计算经典占据与非对角相干的弛豫，并比较它们的速度。

第十四章刻画混态纯化的全部环境自由度和最大重叠；第十五章用效应算子和两类迹范数估计比较迹距离与保真度。

第二十章用相对熵数据处理证明投影测量熵界及互无偏基取等情形；第二十一章证明含量子旁信息的条件熵不确定性，并比较纯纠缠与经典记录。
