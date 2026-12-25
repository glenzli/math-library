# 算子代数

先处理一个可完全计算的例子，再建立算子代数的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [矩阵星代数及其具体表示](01_operator_algebras_foundations.md)
2. [矩阵代数上的态与密度矩阵](02_finite_operator_states.md)
3. [矩阵状态映射为何也能反过来作用于观测量](03_finite_matrix_channel_duality.md)
4. [矩阵代数中的条件期望](04_matrix_conditional_expectation.md)
5. [在算子子代数里取逆和开方](05_concrete_cstar_spectrum_and_order.md)
6. [从一个态造出它的表示](06_positive_functionals_and_gns.md)
7. [延拓一个态，用所有态重建表示](07_state_extensions_and_universal_gns_representation.md)
8. [弱、强算子闭包与双交换子](08_operator_topologies_and_the_bicommutant.md)
9. [一般矩阵条件期望与交换方](09_general_matrix_expectations_and_commuting_squares.md)
10. [Schwarz 缺陷、乘法域与固定代数](10_schwarz_defect_multiplicative_domain_and_fixed_algebra.md)
11. [外围谱、遍历平均与条件期望](11_peripheral_spectrum_and_ergodic_expectation.md)
12. [有限维 Lindblad 生成元与 Choi 压缩](12_finite_lindblad_generators_and_choi_condition.md)
13. [强逼近能不能始终待在单位球内](13_kaplansky_density_and_bounded_strong_approximation.md)
14. [迹类泛函为何是弱闭代数的自然读数](14_trace_class_predual_and_ultraweak_continuity.md)
15. [把有限矩阵接成一个带迹的弱闭代数](15_infinite_matrix_tensors_and_trace_expectations.md)
16. [没有最小投影，但投影的大小可连续变化](16_hyperfinite_factor_and_continuous_projection_dimension.md)
17. [范数闭包里的投影，为什么仍保持有限层的秩](17_norm_closed_matrix_unions_and_dyadic_projection_k0.md)
18. [有多个矩阵块时，相同的迹可能藏住不同的秩](18_af_rank_direct_limits_traces_and_infinitesimals.md)
19. [Toeplitz 代数：单边位移怎样留下圆周符号](19_toeplitz_extension_and_hardy_compression.md)
20. [从 Toeplitz 符号的绕数计算 Fredholm 指数](20_toeplitz_fredholm_index_and_winding.md)
21. [把单边位移换成一棵词树，真空缺口留下什么商](21_fock_row_isometries_and_cuntz_toeplitz_quotient.md)
22. [平均掉词长差以后，为什么还剩整层矩阵](22_cuntz_gauge_core_and_equivariant_uniqueness.md)
23. [词压缩怎样证明 Cuntz 代数简单且纯无限](23_cuntz_word_compression_simplicity_and_pure_infiniteness.md)
24. [词空间的 Gibbs 态与 Cuntz 的临界逆温](24_cuntz_toeplitz_kms_and_gibbs_critical_temperature.md)
25. [整数交叉积：看见常数项，怎样找回整个算子](25_integer_crossed_products_and_fejer_coefficients.md)
26. [无理旋转为何只容许一份迹，有理旋转为何留下矩阵商](26_rotation_algebras_simplicity_traces_and_matrix_images.md)
27. [位移的两个缺陷怎样进入 K 理论的六项列](27_six_term_k_theory_and_toeplitz_defect_index.md)
28. [交叉积的 Toeplitz 扩张与旋转代数的 K 群](28_pimsner_voiculescu_toeplitz_extension_and_rotation_k_groups.md)
29. [沿一条图的路径，怎样拼出矩阵核](29_finite_graph_cstar_algebras_and_gauge_core.md)
30. [顶点还没有走出第一步，怎样进入 K 群](30_graph_toeplitz_defects_and_integer_k_groups.md)
31. [在图算子代数里删去顶点，为什么还会迫使别的顶点消失](31_graph_gauge_invariant_ideals_and_saturated_hereditary_sets.md)
32. [图上的 KMS 态，为什么只用一列顶点权重就能写完](32_graph_kms_vertex_eigenvectors_and_faithful_quotients.md)
33. [给路径添同一条尾巴，怎样消掉所有长度差](33_graph_condition_l_aperiodic_path_compression_and_uniqueness.md)
34. [图代数何时简单，怎样在正元下面找到真无限投影](34_finite_graph_cofinality_simplicity_and_properly_infinite_corners.md)
35. [矩阵因子的 Jones 投影、基本构造与指数](35_matrix_factor_jones_projection_and_finite_index.md)
36. [矩阵 Jones 塔与 Temperley–Lieb 关系](36_finite_matrix_jones_tower_and_temperley_lieb_relations.md)
37. [只给代数运算和范数，怎样重新得到算子](37_abstract_cstar_positivity_and_gelfand_naimark.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第一至四章用矩阵、伴随和正交投影，可先读[《线性代数》](https://github.com/glenzli/math-library/blob/main/books/linear-algebra/README.md)及[《泛函分析》第五章](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/05_hilbert_space_and_orthogonal_projections.md)。进入具体表示前可核对[《泛函分析》第十五章](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/15_resolvent_and_spectral_radius.md)的复算子谱和谱半径公式。

第五章把有限维计算推广到具体含幺 $C^*$ 代数，第六章用正泛函构造表示，并以交换子刻画纯态。第七章延拓态、恢复范数并拼成通用 GNS 表示。要从抽象公理出发，可在第七章后接读[第三十七章](37_abstract_cstar_positivity_and_gelfand_naimark.md)，先用谱证明平方为正，再构造分离所有元素的态及其直和表示，并给出无单位情形的单位化。第八章比较强弱算子拓扑，用双交换子描述含幺星子代数的闭包。

第九章从块压缩推广到任意矩阵星子代数的保迹条件期望，并量化交替投影。第十章把完全正映射的两个 Schwarz 等号合为乘法域判据，再求保迹映射的固定代数。

第十五章从无限矩阵张量建立忠实正规迹及逐层条件期望；第十六章计算超有限因子的中心、证明投影迹比较，并在每个非零角中构造连续的投影迹刻度。

第十九章证明单边位移生成的 Toeplitz 代数以紧算子为核、圆周连续函数为商，精确计算本质范数。第二十章用可逆的模紧逆判定 Fredholm 性，由符号绕数计算指数，并区分纯 Toeplitz 算子与任意紧扰动的核与余核。

第二十三章用标记词压缩消去不同词长度的项，证明 Cuntz 代数简单且纯无限；第二十四章分类规范动力学的 KMS 态，算出词空间 Gibbs 态及其降到 Cuntz 商的临界温度。

第二十五章由协变表示构造整数交叉积，用圆周平均与 Fejér 和恢复元素；第二十六章对比无理旋转的简单性与唯一迹、有理旋转的有限矩阵商。

第二十七章把位移的两个缺陷投影读成六项正合列中的指标，计算 Toeplitz 代数；第二十八章构造交叉积的 Toeplitz 扩张，识别 Pimsner–Voiculescu 比较映射并求旋转代数的两个 K 群。

第二十九章从有限路径拼出图算子代数的矩阵核并证明规范唯一性；第三十章在有限路径空间中定位各顶点的真空缺陷，由六项正合列得到整数矩阵的核、余核及单位元类。

第三十一章把规范不变理想识别成饱和遗传删点；第三十二章用矩阵核和顶点邻接方程分类图代数的规范 KMS 态，并找出每个态忠实所在的删点商。

第三十三章用非周期路径压缩证明有出口条件下的 Cuntz–Krieger 唯一性；第三十四章给出有限无汇图代数的简单性判据，并在任一非零遗传子代数中构造真无限投影。

第三十五章从迹正交投影求矩阵因子的基本构造及两种指数；第三十六章将迭代写成张量塔，逐个坐标验证 Temperley–Lieb 关系与 Markov 迹递推。
