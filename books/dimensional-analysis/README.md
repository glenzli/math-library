# 量纲分析

本书从具体例子进入量纲分析，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [量纲矩阵为什么能读出无量纲组合](01_introduction_to_dimensional_analysis.md)
2. [缩尺模型为什么不总能同时匹配两种力](02_dynamic_similarity.md)
3. [尺度对称怎样把扩散方程压缩成常微分方程](03_self_similar_unit_profile.md)
4. [非线性扩散为何会有真正的前沿](04_nonlinear_diffusion_finite_front.md)
5. [扩散趋弱时，为什么梯度反而变大](05_advection_diffusion_boundary_layer.md)
6. [流速不均匀时，哪个速度决定出口层](06_variable_drift_outflow_and_uniform_layers.md)
7. [出口减速到零，薄层会变多厚](07_degenerate_drift_and_turning_point_layers.md)

8. [两端各有一个边界层，怎样把它们拼成一个近似](08_two_boundary_layers_and_uniform_composites.md)
9. [把多一点网格放在薄层里，能多看清什么](09_layer_adapted_meshes_and_interpolation.md)
10. [振幅只变一点，为什么过几圈后就对不上相位](10_secular_phase_and_poincare_lindstedt.md)
11. [快振动留着不管，能不能先算慢变化](11_slow_time_and_first_order_averaging.md)
12. [一阶平均为零，长时间里为什么仍会漂移](12_zero_mean_and_second_order_averaging.md)
13. [两倍频率调弹簧，什么时候振幅会长大](13_parametric_resonance_and_floquet_multipliers.md)
14. [近共振直接受迫、相位滞后与长期响应](14_direct_forcing_near_resonance_and_phase_lag.md)
15. [弱 Duffing 非线性的振幅曲线、稳定支与周期折叠](15_duffing_amplitude_curve_and_periodic_folds.md)
16. [两只自由振子恰成倍频，快振动为什么还能慢慢传递能量](16_internal_resonance_and_two_mode_averaging.md)
17. [能量搬到另一支时，什么时候搬得完，什么时候会折回来](17_modal_exchange_turning_points_and_detuning_limits.md)
18. [慢扫鞍结的尺度与 Airy 延迟](18_dynamic_saddle_node_scaling_and_airy_delay.md)
19. [有限初值如何选中 Airy 支，有限阈值何时跨过](19_finite_entry_airy_selection_and_threshold_exit.md)
20. [离散尺度协变与对数周期修正](20_discrete_scaling_and_log_periodic_corrections.md)
21. [正则变动及积分尺度的临界指数](21_regular_variation_and_integral_scaling_thresholds.md)
22. [由目标响应反求尺度：正则变动的反函数与复合律](22_regular_variation_inverse_scales_and_composition.md)
23. [两个渐近响应的卷积与 Laplace 变换常数](23_regular_variation_convolution_beta_and_laplace_abelian.md)
24. [只看低频变换，什么时候能反推出累计的量](24_positive_measure_laplace_tauberian_and_scaled_mass.md)
25. [累计量的尺度已知道，什么时候才能读出当下速率](25_monotone_density_recovery_and_oscillation_obstruction.md)

26. [第二十六章　已知响应的第二项渐近，为什么积分的第二项未必还是幂函数](26_two_term_power_integrals_and_boundary_corrections.md)
27. [第二十七章　低频 Laplace 读数也有第二项，为何正性仍未保证累计量的第二项可逆](27_two_term_laplace_abelian_and_tauberian_obstruction.md)

28. [第二十八章　响应尺度的第二项怎样传入反函数，又怎样在串联变换中消失](28_two_term_power_inverse_and_composition_cancellation.md)
29. [第二十九章　逆尺度带对数时，怎样求下一项；主指数为零又为何完全不同](29_logarithmic_inverse_corrections_and_zero_index_instability.md)

30. [第三十章　没有单调性时，固定倍率的正则变动仍能控制所有相近倍率吗](30_measurable_regular_variation_uniformity_potter_bounds.md)
31. [第三十一章　不规则慢变函数为什么总能换成具有小对数导数的平滑等价函数](31_slow_variation_integral_representation_smooth_equivalence.md)

32. [第三十二章　反演任意慢变修正时，怎样从原因子构造 de Bruijn 共轭因子](32_de_bruijn_conjugacy_and_general_asymptotic_inverses.md)
33. [第三十三章　拉伸对数慢变因子为何不能简单取倒数，怎样用有限次反演恢复正确精度](33_stretched_log_conjugacy_and_finite_inverse_iterations.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三、四章可以连读：从线性扩散的高斯剖面过渡到非线性扩散的有限前沿；第五章从稳态输运与出口条件得到另一个长度尺度。第六章处理局部速度控制的非退化出口层，第七章比较退化出口和内部转向处的 Gaussian 或高阶尾积分。后续可结合复合近似与数值网格分辨率讨论更复杂的边界。

第八章以最大值原理控制双边界层复合误差；第九章把指数尾部阈值转化为分层网格转接点，并分清插值误差和离散求解误差。

第十六章平均出二比一内部共振的慢方程；第十七章用两条守恒量解释模态交换的转向、双根耗时和失谐上限。

第二十章辨别连续尺度协变、离散尺度及对数周期修正；第二十一章以正则变动统一渐近响应与积分尺度的临界指数。

第二十四章由正测度的低频 Laplace 读数反推累计质量，第二十五章再用单调密度条件把累计量的尺度转成点态速率。

第二十六章严格区分两项幂积分的非临界、对数与全局常数修正，并计算对数慢变化的相对次项；第二十七章证明低频Laplace两项展开及临界转换，以正测度振荡尾部反例说明二阶Tauberian障碍，并在余累计具额外单调性时恢复第二项。

第二十八章在明确两项幂展开下证明严格逆函数的次项与精度判据，并分类复合修正的竞争和消项；第二十九章细化幂与对数的逆尺度展开，给出零指数反演的三种误差敏感情形及快速变动结论。

第三十章在可测正则变动的比例定义下，借两个大测度集合的交叠证明移动倍率局部一致性，推出双向 Potter 幂界及无单调性的积分渐近；第三十一章在对数尺度构造移动平均与光滑平均，严格证明 Karamata 积分表示及光滑渐近等价代表，区分函数值等价与原函数导数的不可替换性。

第三十二章用一致正则变动和光滑等价代表证明一般正指数响应的双侧渐近逆、de Bruijn 共轭的存在唯一性、常数律及倒数判据；第三十三章以拉伸对数慢变因子说明倒数判据的临界指数，并证明固定轮数反演的精确误差主项和相对等价所需的有限迭代次数。
