# 小波分析

本书从具体例子进入小波分析，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [成对平均和差怎样构成 Haar 系数](01_introduction_to_wavelet_analysis.md)
2. [从局部平均到区间上的 Haar 基](02_dyadic_averages_and_continuous_haar_basis.md)
3. [整条实线上的 Haar 多分辨率](03_real_line_multiresolution_haar.md)
4. [两个短滤波器怎样做到完全重建](04_finite_orthogonal_filter_banks.md)
5. [有限小波怎样处理边界，怎样只留几项](05_periodic_finite_wavelets_and_sparse_approximation.md)
6. [小波阈值怎样把噪声和细节分开](06_orthogonal_wavelet_thresholding_and_risk.md)
7. [四个权怎样长成连续尺度函数](07_four_tap_cascade_and_scaling_function.md)
8. [由四抽头尺度函数得到连续小波基](08_continuous_four_tap_wavelet_basis.md)
9. [一个跳变正好落在格线上，小波还能看见吗](09_haar_jumps_and_shifted_grids.md)
10. [逐层细节能量，怎样量出半阶以下的光滑](10_haar_fractional_sobolev_norms.md)
11. [允许只留 N 项时，系数要衰减多快](11_best_n_term_approximation_and_weak_sequences.md)
12. [分片光滑能压缩多少，边缘何时成瓶颈](12_piecewise_smooth_signals_and_tensor_edges.md)
13. [先预测奇数点，再用差值校正粗尺度](13_wavelet_lifting_predict_update_and_moments.md)
14. [何时能把一个有限滤波器拆成一串提升步](14_polyphase_laurent_matrices_and_lifting_factorization.md)
15. [当平移和尺度都连续时，小波怎样把信号合回去](15_continuous_wavelets_and_calderon_reconstruction.md)
16. [给细尺度加权，能测全局光滑，也能看见一个尖点](16_continuous_wavelet_sobolev_energy_and_local_cusps.md)
17. [粗带与细带都可再分，怎样剪树才仍是一组基](17_wavelet_packet_trees_and_orthogonal_prunings.md)
18. [怎样在一棵小波包树里挑出最省的一组基](18_best_basis_dynamic_programs_and_hard_budgets.md)
19. [频段可以重叠，为什么小波系数还能恰好保能量](19_bandlimited_dyadic_parseval_wavelet_frames.md)
20. [采样位置有一点漂移，小波还能不能稳定重建](20_wavelet_translation_jitter_and_stable_reconstruction.md)
21. [小波阈值的 Stein 风险估计](21_stein_risk_for_wavelet_thresholds.md)
22. [分组 James–Stein 与正部收缩](22_block_james_stein_and_positive_part_shrinkage.md)
23. [取整后仍可逆的五三提升](23_integer_lifting_five_three_and_rounding_offsets.md)
24. [整数提升的尖锐逆误差与多层预算](24_integer_lifting_sharp_inverse_error_and_multilevel_budgets.md)

25. [带限非紧框架的精确界与规范对偶](25_nontight_bandlimited_wavelet_frames_and_canonical_duals.md)
26. [有限系数删除的 Gram 判据与校正逆](26_finite_frame_coefficient_deletions_and_gram_certificates.md)

27. [不只分解低频：小波包的正交树与多种可选基](27_haar_wavelet_packets_and_orthogonal_basis_trees.md)
28. [在小波包树上寻找最佳基：可加成本与严格预算](28_best_basis_dynamic_programming_and_leaf_budgets.md)
29. [同一段数据平移一格，去噪结果为什么不该变样](29_cycle_spinning_and_shift_equivariant_denoising.md)
30. [冗余小波先阈值再合成，为什么未必解了分析范数优化](30_parseval_shrinkage_and_analysis_proximal_certificates.md)

31. [第三十一章　函数有无数个小起伏时，只凭总变差仍能保证多少项小波逼近](31_bounded_variation_haar_weak_sequence_and_sharp_rates.md)
32. [第三十二章　不允许随意挑选系数，而要逐级切分网格时，BV 逼近还能保持最优速度吗](32_adaptive_dyadic_tree_approximation_of_bv_functions.md)

33. [第三十三章　从分段常数平均改为折线插值，帐篷系数怎样记录连续函数的正则性](33_faber_schauder_expansion_and_holder_regularities.md)
34. [第三十四章　把帐篷函数求导就回到 Haar：能量正交与任意二进网格的锐误差](34_faber_schauder_energy_and_sharp_local_interpolation.md)

35. [第三十五章　给每个 Faber–Schauder 帐篷一个独立高斯系数，就得到 Brownian 连续路径](35_levy_ciesielski_brownian_faber_schauder_series.md)
36. [第三十六章　二进折线何时逼近 Brownian 路径，最大误差为什么多一个对数](36_brownian_bridge_dyadic_interpolation_sharp_uniform_rate.md)

37. [第三十七章　Haar 系数怎样精确测量局部平均振荡：二进 BMO 和消失振荡](37_dyadic_haar_bmo_carleson_and_vanishing_oscillation.md)
38. [第三十八章　一次平均振荡为什么已有指数尾界，Carleson 树能量又怎样控制副乘积](38_dyadic_john_nirenberg_carleson_embedding_and_paraproducts.md)

39. [第三十九章　把 Haar 能量沿路径开平方：二进 Hardy 空间与 BMO 的对偶](39_dyadic_square_hardy_space_feffer_pairing_and_bmo_duality.md)
40. [第四十章　用平方函数的停止区间把 Hardy 函数拆成局部原子](40_dyadic_hardy_atoms_square_stopping_and_maximal_control.md)

41. [第四十一章　独立改变每个 Haar 系数的符号，为什么还能在所有中间积分指数下控制范数](41_dyadic_haar_transform_weak_type_and_lp_boundedness.md)
42. [第四十二章　给 Haar 系数抛硬币：平方函数与普通 Lp 范数的等价及无条件展开](42_randomized_haar_square_function_equivalence_and_unconditional_basis.md)

43. [第四十三章　如果距离改由二分树决定，分数差分能量如何在 Haar 基上精确对角化](43_dyadic_ultrametric_fractional_energy_haar_eigenvalues.md)
44. [第四十四章　二分谱的指数演化为何保持非负：热半群的层均值表示与热迹增长](44_dyadic_fractional_heat_semigroup_positive_kernels_and_trace.md)

45. [第四十五章　二分分数势算子的范数提升与 Hardy–Littlewood–Sobolev 型界](45_dyadic_fractional_potential_hls_and_weak_endpoint.md)
46. [第四十六章　二分分数 Sobolev 空间的临界嵌入与 Hölder 正则性](46_dyadic_fractional_sobolev_embedding_and_sharp_thresholds.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第五章区分周期边界与真实接缝，给出正交变换的最佳少项逼近。第六章在有限高斯观测中分析软硬阈值和误差；第七、八章从四抽头权构造连续尺度函数、实线正交小波基和定量逼近。这是一个固定四抽头系统的证明，不代替一般滤波器收敛与正则性理论。第九章回到 Haar 系统识别跳变与网格位相，第十章用 Haar 层能量等价刻画半阶以下的分数 Sobolev 正则性。第十一章通过重排平方尾和刻画最佳少项逼近与弱序列界；第十二章用消失矩和边缘盒计数解释一维分片光滑与高维张量边缘的不同速率。

第十九章以频域平方分割构造离散 Parseval 小波框架；第二十章给出不同平移微扰下的稳定界和已知位置的重建迭代。

第二十一章用高斯分部积分得到固定阈值的风险读数，区分阈值选择与跳跃修正；第二十二章转向固定分组收缩，计算 James–Stein 风险及正部改进。

第二十五章以尺度平方和精确读出带限小波框架界，构造无需改变伸缩平移方式的规范对偶，证明冗余系数的最小范数和规范拟合误差。

第二十六章用被删原子的有限 Gram 矩阵及有限秩逆刻画精确恢复，对带限二进框架区分任意有限删除的可行性与连续多删的稳定下界退化。

第二十七章从有限 Haar 正交拆分构造包树、完整剪枝基、Walsh 末层及全词典冗余。

第二十八章以可加成本动态规划证明最佳小波包基、叶预算精确求解、罚参数局限和保留系数预算联合优化。

第二十九章将循环相位平均写成等变的 Parseval 收缩；第三十章比较冗余框架逐项阈值和分析范数近端，并给出可直接核对的证书。

第三十一章用一维 BV 的同层局部变差预算证明 Haar 系数的弱序列计数与最佳少项锐速度，覆盖无数个跳点；第三十二章以变差阈值构造有限二叉切分树，证明树约束下仍有同阶最优量级，并区分自由稀疏与完整祖先链的预算。

第三十三章从二进折线插值建立 Faber–Schauder 一致展开与 Hölder 系数充要刻画，给 Lipschitz 端点反例；第三十四章通过帐篷导数的 Haar 正交关系得到精确 Sobolev 能量、任意有限二进树上的唯一能量最优插值、局部锐点值界与祖先约束预算递推。

第三十五章建立 Lévy–Ciesielski Brownian 运动的 Gaussian Faber–Schauder 级数、一致收敛和中点创新独立性；第三十六章用独立 Brownian bridge 分解、反射原理及极值尾概率的 Borel–Cantelli 双边估计，证明二进折线一致误差的锐几乎处处渐近常数。

第三十七章由局部 Haar Parseval 恒等式得到二进 BMO 平方振荡的精确 Carleson 树能量刻画、细尺度截断与 VMO 充要条件及乘子不变性；第三十八章通过递归停止区间证明二进 John–Nirenberg 指数尾、一次平方振荡等价和各阶矩，再由最大算子界建立 Carleson 嵌入和 Haar 副乘积有界性的双向判据。

第三十九章从累计平方能量与 Carleson 树总量直接证明二进 Fefferman 配对，建立均值零平方 Hardy 空间的完备性、稠密性及 Hardy–BMO 对偶，并构造不属于 Hardy 空间的普通可积函数；第四十章以累计平方能量的停止层构造局部原子，证明范数等价与有符号最大函数控制，说明取消条件与配对的局部意义。

第四十一章通过大平均区间停止的 Calderón–Zygmund 分解、层蛋糕积分和对偶性证明任意实 Haar 对角变换的弱一型及中间 Lp 强界；第四十二章由独立符号矩估计与随机变换推出完整二进平方函数的 Lp 等价及任意顺序的无条件 Haar 展开。

第四十三章以最小共同二分祖先定义超度量分数能量，精确对角化 Haar 谱、构造闭二次型及谱隙；第四十四章指数化该谱，证明热半群的正权层均值表示、共同祖先热核及热迹双侧尺度界。

第四十五章以正几何权均值表示二分分数势，证明极大函数估计、分层点态界、HLS 型强弱端点及尖锐性；第四十六章利用势空间 Hilbert 等距表示，建立亚临界尖锐可积性、临界无界反例与超临界最优二分 Hölder 正则性。
