# 微局部分析

先处理一个可完全计算的例子，再建立微局部分析的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [局部化如何区分 Fourier 方向](01_microlocal_analysis_foundations.md)
2. [分布导数怎样读出跳跃](02_distributional_jumps_and_fourier_tail.md)
3. [函数连续时跳变为何还会留下频域痕迹](03_localized_derivative_singularity.md)
4. [紧支撑分布的 Fourier 变换](04_fourier_transform_of_compact_distributions.md)
5. [波前集与锥内局部化](05_wavefront_sets_and_conical_localization.md)
6. [弯曲的面上，奇性仍然只指向法线吗](06_wavefront_of_graph_singularities.md)
7. [微分方程能在哪些方向排除奇性](07_constant_coefficient_microlocal_ellipticity.md)
8. [算子可以看得很远，奇性为什么仍留在原处](08_pseudodifferential_symbols_and_pseudolocality.md)
9. [一个断面随流移动时，原来的奇性朝哪里去](09_wavefront_pullback_and_transport_propagation.md)
10. [两个奇性相遇，什么时候仍能相乘](10_wavefront_products_and_opposite_directions.md)
11. [沿一条方向积分，会留下哪些奇性](11_fiber_integration_and_wavefront_pushforward.md)
12. [振荡最剧烈时，为什么反而只剩几个点](12_one_dimensional_stationary_phase_and_fresnel_factor.md)
13. [两个驻点合并时，Airy 尺度从哪里来](13_cubic_stationary_points_and_airy_scaling.md)
14. [先乘局部系数，再滤波，会多出什么](14_symbol_composition_with_localized_coefficients.md)
15. [把椭圆方程倒过来，剩下的误差能压到多低](15_finite_elliptic_parametrices_and_local_regularity.md)
16. [一个鞍点同时向上和向下弯，振荡留下什么](16_multidimensional_stationary_phase.md)
17. [驻点连成一片，为什么只按法向维数衰减](17_morse_bott_clean_stationary_phase.md)
18. [驻点穿过端点与不完整 Fresnel 过渡](18_endpoint_stationary_phase_and_fresnel_transition.md)
19. [四次尖点与 Pearcey 过渡](19_quartic_cusp_and_pearcey_transition.md)
20. [Weyl 中点核与线性辛协变](20_weyl_wigner_and_linear_symplectic_covariance.md)
21. [振子 Mehler 核与精确旋转](21_oscillator_mehler_kernel_and_exact_egorov.md)

22. [Husimi 正测量与半经典 Wigner 测度](22_husimi_positivity_and_semiclassical_measures.md)
23. [振子准模的能量壳与旋转不变性](23_oscillator_quasimodes_and_invariant_wigner_measures.md)

24. [Weyl–Moyal 乘积与 Fourier 矩交换子界](24_weyl_moyal_products_and_fourier_moment_commutators.md)
25. [有界 Egorov、准模的能量壳及不变测度](25_bounded_egorov_and_invariant_semiclassical_measures.md)
26. [自由 Wigner 剪切与波包展开时标](26_free_schrodinger_wigner_shear_and_packet_spreading.md)
27. [二次伸缩的对数时间与临界形状](27_quadratic_dilation_and_logarithmic_packet_scale.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第六章直接从 Fourier 变换核对曲面密度与跨面的跳跃为何只带法向奇性；第七章证明常系数微分算子的逐方向椭圆正则性。第八章把次序估计推广到有位置依赖的符号，第九章证明波前的换坐标法则，并沿输运流追踪奇性。第十章用频率卷积证明分布乘积的反向波前判据；第十一章从 Fourier 切片证明正合投影的波前包含，并计算曲线投影的尖峰。一般符号合成、椭圆参数子和非输运主型的传播可接着阅读。

第十四章用右乘系数的 Fourier 卷积给出有限符号合成和交换子余项；第十五章逐阶构造左椭圆参数子，并用嵌套窗证明光滑变系数方程的内部 Sobolev 正则性。

第十六章从带符号的二次相位推到多维驻相；第十七章沿临界集积分，把衰减幂次与相位系数归给非退化的法向方向。

第十八章给出驻点穿过硬端点的两项一致展开；第十九章从三根的尖点边界推出两种参数缩放，并证明四次 Pearcey 振荡和矩的统一尾界。

第二十章以中点核与 Wigner 函数证明三种线性辛操作的精确协变；第二十一章用 Hermite 生成函数核验 Mehler 核，并分清相空间旋转与波函数整体相位。

第二十二章从相干态的高斯探针得到正 Husimi 测度和 Weyl 读数的误差界；第二十三章区分振子准模的能量定位与旋转不变性，并用相邻本征值的叠加核对临界残差。

第二十四章以 Weyl 平面波的斜对称相位建立有限 Fourier 测度符号的结合乘积，证明交换子的三阶矩二次余项及常数锐性。

第二十五章通过有限时间的经典矩预算与 Duhamel 积分证明有界光滑 Hamilton 量的 Egorov 关系，区分准模能量定位、流不变性与质量逃逸。
