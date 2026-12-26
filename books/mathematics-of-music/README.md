# 音乐的数学

本书从具体例子进入音乐的数学，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [纯五度为何不能绕十二次恰好回来](01_introduction_to_mathematics_of_music.md)
2. [近频率的两个音怎样产生有节奏的拍](02_musical_beats.md)
3. [基频相同的两个音为何听起来不同](03_harmonic_spectrum_timbre.md)
4. [房间的长宽怎样决定特别响的音](04_room_mode_two_dimensional.md)
5. [把几次鼓点尽量匀地放在一圈里](05_balanced_rhythms_and_cyclic_windows.md)
6. [两条鼓轨什么时候会撞拍](06_polyrhythm_alignment_and_fourier_periods.md)
7. [弦有弯曲刚度，八度为何会拉宽](07_stiff_strings_and_stretched_octaves.md)
8. [调一个音是在调一张音程网](08_interval_graphs_and_weighted_tuning.md)
9. [同样多的音程，为什么不是同一个和弦](09_pitch_class_intervals_and_autocorrelation.md)
10. [沿音级圆移动声部：前缀和的中位数](10_cyclic_voice_leading_and_prefix_medians.md)
11. [把八度切成几格，怎样给纯五度找最接近的一格](11_equal_octave_divisions_and_farey_fifths.md)
12. [音差被抹掉以后，五度与大三度怎样分担误差](12_syntonic_comma_and_weighted_meantone.md)
13. [同一句旋律弹得快慢不同，怎样把时间重新对齐](13_dynamic_time_warping_for_performances.md)
14. [漏音和装饰音，为什么不能都交给时间拉伸](14_sparse_score_alignment_with_affine_gaps.md)
15. [短时 Fourier 分帧与重叠相加重建](15_short_time_fourier_windows_and_overlap_synthesis.md)
16. [从相邻帧的相位差估计局部音高](16_phase_differences_and_local_pitch_frequency.md)
17. [基频谱线缺了，自相关还能认出多长的周期](17_missing_fundamental_and_autocorrelation_period.md)
18. [倒谱怎样把重复间隔同平滑包络分开](18_real_cepstrum_and_harmonic_envelopes.md)
19. [把一段声音拉长时，怎样不把每个音也压低](19_phase_vocoder_hop_changes_and_pure_tone_exactness.md)
20. [多只乐音共用一帧，为什么要分开传播相位](20_coherent_frequency_masks_and_overlap_error_bounds.md)
21. [一帧里有哪些音：从非负功率模板到活动音证书](21_polyphonic_power_templates_and_support_certificates.md)
22. [这一帧真的起了新音吗：系数序列的总变差](22_temporally_fused_voicing_and_onset_thresholds.md)
23. [敲出来的几下，够不够确定一张等距拍格](23_beat_grid_aliases_and_bounded_timing_certificates.md)
24. [拍速渐变时，节拍为什么不能逐个选最响的起音](24_beat_path_dynamic_programming_and_meter_phase.md)
25. [圆周平衡节奏与机械词的分类](25_balanced_cyclic_rhythms_and_mechanical_words.md)
26. [Euclid 间隔递推与循环节奏频谱](26_euclidean_gap_recursion_and_cyclic_rhythm_spectrum.md)
27. [大、小三和弦上的两种二面体群作用](27_triadic_contextual_involutions_and_dual_dihedral_actions.md)
28. [共同音和弦图的最短路径与 Fourier 谱](28_triadic_plr_graph_distances_and_fourier_spectrum.md)
29. [加权三和弦游走：奇偶约束与惰性混合的精确谱](29_weighted_triadic_walks_parity_and_lazy_spectral_mixing.md)
30. [加权三和弦图的生成树多项式与边型出现概率](30_weighted_triadic_spanning_trees_and_edge_inclusion_polynomial.md)
31. [三点音级统计与移调唯一性](31_pitch_class_triple_correlations_and_bispectrum.md)
32. [双谱切片的相位闭合与误差证书](32_pitch_class_bispectral_phase_error_and_cycle_closure.md)

33. [第三十三章　把循环音级上的有限子集按平移与反射分类，到底有多少种](33_pitch_class_subset_orbits_necklace_bracelet_counts.md)
34. [第三十四章　循环集合自己的周期能有多短，怎样把真正满周期的类型精确分离出来](34_primitive_cyclic_subsets_and_reflection_orbit_counts.md)

35. [第三十五章　相同的差值重数并不唯一确定有限点集：直和反转与循环提升](35_abstract_homometric_sets_direct_sum_and_cyclic_lifting.md)
36. [第三十六章　整数点集的二阶信息等价类可以完全分解为互反多项式因子](36_integer_autocorrelation_reciprocal_factor_classification.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

前六章从音律、拍和频谱走到房间模态与节奏。第七章在简支刚弦模型中比较非谐分音和不同八度匹配；第八章把多个相互牵制的目标音程放入一张加权图，分辨精确相容与最小二乘折衷。

第九章用循环自相关说明音程向量保留及丢失的信息；第十章将音级配对变成圆边上的净流，从中位数读出最小代价。

第十三章把同一旋律的两次录音按时间重排；第十四章区别重复配帧与真实漏音、加音，并把演奏速度限制放进对齐。

第十九章以分析和合成帧距的差验证纯音保调；第二十章按频带锁定相位，用独立泄漏与窗口覆盖估计合成误差。

第二十一章用功率模板逐帧解释和弦，区分拟合唯一与活动音唯一；第二十二章在帧间用总变差代价检验起音和融合阈值。

第二十三章区分等距拍格的倍速歧义、编号与容差，并给出可行拍距证书；第二十四章在局部拍距连续的约束下精确找候选路径，再独立核对小节起拍相位。

第二十五章用窗口计数与前缀偏差分类圆周平衡节奏，并证明全部尺度的整数方差最优；第二十六章由相邻起音导出 Euclid 递推，以及离散频率和循环相关的精确公式。

第三十三章通过Burnside引理精确计数固定基数循环集合的平移、二面体轨道及反射自配对类型；第三十四章以普通及重复因子加权的Möbius反演求最小周期和原始镜像分类，区分均匀实际集合与均匀等价类的抽样。

第三十五章用抽象整数集合直和反转构造同差值重数非等价集、证明循环无混叠提升及指数多个非等价类；第三十六章通过首一整系数多项式的互反不可约因子分配完整刻画整数自相关等价集合，由平方和刚性保证二值系数，并计算反射识别后的精确类数。
