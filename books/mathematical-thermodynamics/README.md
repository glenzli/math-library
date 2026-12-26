# 热力学的数学基础

从平面状态空间上的曲线积分出发，需要一元微积分、二元微分和简单理想模型。

当前版本为扩写中的阶段稿。

## 正文

1. [状态函数、路径积分与功](01_state_functions_and_path_integrals.md)
2. [状态微分与相容关系](02_exactness_and_maxwell_relations.md)
3. [理想气体的熵与可逆路径](03_ideal_gas_entropy_and_reversible_paths.md)
4. [改变控制变量：自由能、焓与热容差](04_thermodynamic_potentials_and_stability.md)
5. [两个物体接触后，平衡温度由什么决定](05_thermal_equilibrium_and_entropy_production.md)
6. [两相共存时，为什么压强不随平均体积改变](06_phase_coexistence_and_convex_envelope.md)
7. [共存压强怎样随温度移动](07_coexistence_curve_and_clapeyron_slope.md)
8. [两个相合成一个时，四次项接管了尺度](08_critical_quartic_modes_and_scaling.md)
9. [化学势与理想混合](09_chemical_potential_and_ideal_mixing.md)
10. [正规溶液与分相](10_regular_solutions_and_demixing.md)
11. [反应能走多远，温度和压强怎样改变平衡](11_ideal_reaction_equilibrium_and_van_t_hoff.md)
12. [多条反应怎样共用一个自由能](12_stoichiometric_classes_and_detailed_balance.md)
13. [负热容分支接上有限热浴，平衡还能稳定吗](13_finite_heat_baths_and_negative_capacity_stability.md)
14. [固定温度为什么会跳过一段能量](14_massieu_duality_and_missing_canonical_energies.md)
15. [有限热体的可逆最大功](15_finite_thermal_reservoirs_and_maximum_work.md)
16. [相对环境的可用功与熵产](16_exergy_and_lost_work_against_an_environment.md)
17. [三种以上的组分，怎样画出共存切平面](17_multicomponent_convexification_and_tangent_planes.md)
18. [三元混合在小扰动下稳定，为什么仍可能分相](18_symmetric_ternary_stability_and_global_demixing.md)
19. [内部结构锁住和放开，量到的热容为什么不同](19_relaxed_heat_capacity_and_constrained_schur_complement.md)
20. [周期加热时，慢下来的热容去哪了](20_complex_heat_capacity_and_relaxation_spectrum.md)
21. [较小的液滴为什么需要较高的蒸气压](21_capillary_chemical_shift_and_critical_droplet.md)
22. [有限蒸气里，能留下的液滴何时成为最省能的状态](22_finite_vapor_reservoir_and_droplet_thresholds.md)
23. [同一股蒸气贴着平壁成核，为什么能少花一部分能量](23_spherical_cap_young_balance_and_heterogeneous_barrier.md)
24. [接触线也要付费时，小液滴还能不能贴住墙](24_contact_line_tension_and_droplet_detachment_thresholds.md)
25. [液面贴上竖直的墙，能升到多高](25_gravity_meniscus_and_young_contact_height.md)
26. [两面墙之间，平均上升多少不必先算出液面](26_parallel_plate_meniscus_area_and_width_asymptotics.md)
27. [单相 Stefan 融化的前沿与潜热平衡](27_one_phase_stefan_melting_and_latent_heat_balance.md)
28. [两相 Stefan 相似解与固侧显热](28_two_phase_stefan_similarity_and_cold_side_heat.md)

- [第二十九章　凝固前沿上的凸起，为什么有些会长大而有些会磨平](29_directional_freezing_morphological_stability_and_capillary_cutoff.md)
- [第三十章　球形晶粒可以保持圆，却留不住原来的大小](30_spherical_freezing_shape_modes_and_radius_instability.md)

31. [同一个热电发电器，最大功率和最高效率为什么不在同一个负载](31_onsager_thermoelectric_power_efficiency_and_tight_coupling.md)
32. [把许多热电元件接起来，耦合能超过其中最强的吗](32_thermoelectric_network_schur_reduction_and_coupling_bound.md)
33. [内可逆热机的接触热阻、最大功率与 Carnot 极限](33_endoreversible_heat_engine_power_and_carnot_limit.md)
34. [旁路漏热与功率、效率的两个最优点](34_heat_leak_maximum_efficiency_and_power_tradeoff.md)
35. [第三十五章　移动或放松一个热陷阱，怎样在规定时间里少做无用功](35_brownian_harmonic_protocols_and_gaussian_dissipation.md)
36. [第三十六章　陷阱不许反转时，怎样尽快放宽一团热涨落](36_nonnegative_stiffness_fastest_expansion_and_clipped_optimum.md)
37. [第三十七章　为什么一次升温过程中可能遇到好几个热容峰](37_schottky_peaks_degeneracy_and_separated_thermal_scales.md)
38. [第三十八章　只测量热容，能够恢复一个系统的能级吗](38_heat_capacity_inverse_finite_spectra_and_temperature_window.md)
39. [第三十九章　为什么谐振子各自难以被激发，一块低温晶体的热容却能呈现幂律](39_harmonic_oscillator_debye_dimension_and_heat_capacity.md)
40. [第四十章　有限晶格在降温时先看见能隙，还是先看见 Debye 幂律](40_periodic_harmonic_lattice_finite_size_thermal_crossover.md)
41. [第四十一章　把两个温度的平衡态放在一起，能否用熵给它们之间的差异定量](41_finite_gibbs_relative_entropy_fisher_and_thermodynamic_length.md)
42. [第四十二章　把温度分成很多小步，每一步怎样安排才使总熵增加最少](42_discrete_thermalization_entropy_and_equal_length_partitions.md)

43. [第四十三章　等热力学长度方案的下一阶误差，为什么只在两端留下一个对数比](43_finite_gibbs_partition_second_order_entropy_correction.md)
44. [第四十四章　两个 Gibbs 平衡态之间的长度，在所有概率分布中是否已经最短](44_finite_gibbs_fisher_sphere_geodesic_and_two_level_equality.md)

45. [第四十五章　三个以上能级使热力学路径偏离最短路径，偏离量由哪些能量矩决定](45_gibbs_fisher_geodesic_curvature_and_local_length_excess.md)
46. [第四十六章　如果允许所有严格正概率态作为中间态，有限步相对熵的最优领先项是什么](46_probability_geodesic_entropy_partitions_and_cubic_asymmetry.md)

47. [第四十七章　把两份概率态混在一起，多出来的熵为何能定义一个真正的距离](47_jensen_shannon_hilbert_metric_and_sharp_hellinger_bounds.md)
48. [第四十八章　混合许多有限概率态时，额外熵正好记录了多少来源标签的信息](48_weighted_mixing_entropy_labels_and_coarse_graining.md)

49. [第四十九章　相对熵背后的共同凸性：有限概率分布的散度、粗粒化及对偶证书](49_convex_f_divergence_data_processing_and_variational_duality.md)
50. [第五十章　随机粗粒化的散度下降有多快：折线凸函数与 Dobrushin 收缩系数](50_dobrushin_hinge_divergence_contraction_and_sharp_erasure.md)

51. [第五十一章　给定矩约束后哪种分布最接近参考分布：相对熵投影、指数族与精确分解](51_finite_entropy_moment_projection_exponential_family.md)
52. [第五十二章　交替修正行和列的概率分布是否会收敛：相对熵边缘投影与矩阵缩放](52_alternating_entropy_marginal_projections_and_scaling_convergence.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与统计力学的有限能级模型、经典力学能量和偏微分方程的传热模型并读。

第三章从可逆熵的相容性检验计算理想气体的热容和绝热路径；第四章换到由温度、压强控制的热力学势，说明稳定性如何决定响应系数。后续可继续讨论热平衡、耗散与统计模型的接口。

第七章把同一等温线的两相比较延伸成温压共存曲线，第八章用四次自由能区分共存、局部失稳与临界响应的三种尺度。

第九、十章转向组成可变的体相，从化学势和理想混合出发，推导正规溶液的公切共存、局部失稳和亚稳区。第十一章建立单一反应方向的理想混合物平衡，分析温压效应；第十二章以详细平衡为条件证明多个反应的自由能耗散和正平衡唯一性。

第十五章以定总熵的能量极小给出有限热体最大功；第十六章引入固定环境，计算可用功、熵产损失及排量功。

第十七章证明多组分相平衡的凸化、相数界与化学势支撑面；第十八章在对称溶液中分开全局凸性、局部稳定与三元试验分相。

第二十五章从重力和壁面自由能推出单壁毛细液面的高度、面积及远场衰减；第二十六章推出双壁的精确平均高度和宽度两端的渐近式。

第二十九章求平面凝固前沿上各波长的热流响应，区分毛细截断和最快增长波数；第三十章在球形前沿上分开大小、平移与形状模态，比较恒温热库与绝热外壁。

第三十一章用 Onsager 矩阵分开热电最大功率与最高效率；第三十二章证明串并联及一般被动双通道网络的端口耦合上界。

第三十三章用有限接触热导求内可逆热机的最大功率与同功率两支；第三十四章加入旁路漏热，比较最高效率与最大功率，算出小漏热的平方根损失。

第三十五章从布朗谐势的概率流求有限时高斯最小耗散；第三十六章在非负刚度约束下求可达时间、分段最优协议和最短时的有限代价。

第三十七章从简并比的热容峰精确关系，证明任意多个分离谱尺度可以分别形成热容极大点；第三十八章通过热容积分和有限指数和逐级识别能级，证明整谱唯一性与有限温度窗口的反演不稳定性。

第三十九章从量子谐振子求 Debye 热容的维数律、Gamma–zeta 系数及高低温边界；第四十章以周期标量晶格精确谱区分有限尺寸能隙、热力学低温律及同时尺度的过渡函数。

第四十一章求有限 Gibbs 族的相对熵、Fisher 信息和热力学长度，以及两能级的精确积分；第四十二章把逐级完全热化的熵代价化为相对熵，证明等热力学长度分区的渐近最优性与有限步驻点方程。

第四十三章从驻点条件证明最优网格的长度二阶一致性和总熵的端点对数修正；第四十四章以概率平方根的球面几何求 Fisher 最短距离，并证明 Gibbs 路径等号恰在不同能级数至多为二时成立。

第四十五章通过能量中心矩计算 Gibbs 根曲线的球面测地曲率及局部长度超额；第四十六章在严格正内侧概率空间求自由中间态有限步相对熵的最优领先项，并计算等长测地线方案三次有向系数与二阶积分修正，区分可行方案精确展开与全路径最小值。

第四十七章从有限态二元混合熵证明 Jensen–Shannon 平方差的 Hilbert 嵌入、度量及尖锐 Hellinger 常数；第四十八章将加权混合熵刻画为来源标签的信息，给出组内外分解、粗粒化的精确损失和等号以及两两几何方差的区别。

第四十九章从概率比的条件平均与 Jensen 凸性建立一般凸散度、粗粒化的精确等号和恢复核、凸共轭对偶以及尖锐 Pinsker 下界；第五十章从带符号折线散度的正负质量与凸函数积分表示证明 Dobrushin 共同收缩界，给出公共标签精确等号、有限块收缩及特定散度的非尖锐情形。

第五十一章研究有限线性矩约束下的相对熵投影、相对内部全支撑、指数族和三项分解；第五十二章精确导出联合概率表逐行逐列的熵投影，证明正参考与边缘约束下交替缩放的整体收敛和唯一最优性。
