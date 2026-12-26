# 样条理论

本书从具体例子进入样条理论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [三点之间的自然三次样条](01_introduction_to_spline_theory.md)
2. [B 样条怎样在局部支撑上拼成常数](02_spline_local_bases.md)
3. [加一个样条节点为什么不必改变原曲线](03_knot_insertion_invariance.md)
4. [分段三次多项式怎样接成 C¹](04_cubic_hermite_piecewise_splines.md)
5. [自然三次样条为什么最小弯曲能量](05_variational_natural_cubic_splines.md)
6. [数据带噪时，样条不必穿过每个点](06_cubic_smoothing_spline_variational.md)
7. [平滑矩阵和不重算的留一预测](07_smoothing_matrix_and_leave_one_out.md)
8. [首尾接成环：周期三次样条](08_periodic_cubic_splines_and_seam_matching.md)
9. [均匀周期网格上的插值误差与频率平滑](09_uniform_periodic_error_and_fourier_smoothing.md)

10. [数据一直往上，三次样条为什么还可能向下](10_monotone_hermite_and_slope_limiting.md)
11. [从一排样条到一张曲面，需要解多大的方程](11_tensor_product_splines_and_interpolation.md)
12. [两端条件选不同，为什么三次样条会少两阶精度](12_spline_boundary_conditions_and_nonuniform_error.md)
13. [端点条件错了，误差能传到第几个网格点](13_spline_boundary_error_localization_and_estimated_slopes.md)
14. [贝塞尔曲线切成两段，为什么形状一点不变](14_bezier_subdivision_and_chord_error.md)
15. [只看控制点在直线哪一侧，能判断几次相交](15_bernstein_sign_variation_and_line_crossings.md)
16. [多给控制点一个权重，贝塞尔曲线就能画准圆弧吗](16_rational_bezier_weights_and_exact_arcs.md)
17. [同一个圆分成几段，为什么结点能改、接缝的速度却要算](17_nurbs_homogeneous_insertion_and_circle_joins.md)
18. [升阶不改贝塞尔曲线，两端的高阶导数又能各自指定吗](18_bezier_degree_elevation_and_endpoint_jets.md)
19. [两片贝塞尔曲面共用一条边，什么时候不会留下折痕](19_bezier_patch_seams_and_geometric_continuity.md)
20. [怎样从一次次插结看出样条配点矩阵的符号](20_spline_collocation_total_nonnegativity_from_insertion.md)
21. [样条不添符号起伏，为什么求回系数时却怕交错噪声](21_variation_diminishing_and_alternating_residual_certificates.md)
22. [精确删结与局部兼容条件](22_exact_knot_removal_and_local_compatibility.md)
23. [近似删结的最优控制点误差与曲线证书](23_approximate_knot_removal_and_uniform_curve_certificates.md)
24. [弯曲刚度变了，接缝处该连续的是哪个量](24_variable_stiffness_splines_and_moment_transmission.md)
25. [给插值样条加张力，三次曲线怎样变成折线](25_tension_splines_and_the_piecewise_linear_limit.md)
26. [折线已经是凸的，为什么三次样条还可能接不出来](26_convex_cubic_hermite_and_slope_interval_propagation.md)
27. [允许补一个结点时，哪些凸数据终于能光滑地接上](27_convex_c1_interpolation_with_one_local_knot.md)

28. [二维薄板样条的双调和核与条件正定](28_thin_plate_splines_biharmonic_energy_and_conditional_positivity.md)
29. [薄板样条的平滑谱、仿射再现与留一误差](29_thin_plate_smoothing_affine_modes_and_leave_one_out.md)
30. [均匀 B 样条导数与系数差分惩罚](30_cardinal_bspline_derivatives_and_coefficient_difference_penalties.md)
31. [周期 P 样条的配点谱与惩罚尺度](31_periodic_pspline_collocation_symbols_and_penalty_scaling.md)
32. [周期 P 样条的曲线一致极限](32_periodic_pspline_uniform_continuum_limit.md)
33. [周期 P 样条的有效自由度与分辨尺度](33_periodic_pspline_trace_scaling_and_resolved_bandwidth.md)

34. [第三十四章　把平滑增益变成空间中的核，为什么四阶平滑反而可能产生负值](34_periodic_smoothing_equivalent_kernels_and_sign.md)
35. [第三十五章　降噪究竟该选多宽的平滑核，怎样由函数光滑性决定误差速度](35_periodic_smoothing_white_noise_risk_and_sobolev_rates.md)

36. [第三十六章　B 样条不求插值方程，只取局部函数值，怎样自动重现直线并计算误差](36_marsden_identity_and_schoenberg_variance.md)
37. [第三十七章　消去 Greville 采样的二次偏差，能否得到不依赖网格均匀性的三阶局部误差](37_local_quasi_interpolation_and_quadratic_reproduction.md)

38. [第三十八章　任意次数的多项式怎样变成局部 B 样条系数：对称极形式与错开参数](38_marsden_polar_forms_and_local_polynomial_coefficients.md)
39. [第三十九章　每个支撑只采样有限个点，怎样实现完整次数重现并控制各阶导数误差](39_full_order_local_quasi_interpolation_and_derivative_estimates.md)

40. [第四十章　任意次数的样条怎样精确保形插结：从截断幂差商到相邻控制系数公式](40_general_degree_bspline_divided_differences_and_knot_insertion.md)
41. [第四十一章　保形插结怎样证明任意次数配点矩阵的全非负和变号缩减](41_general_degree_collocation_total_nonnegativity_and_sign_variation.md)

42. [第四十二章　实直线上的均匀样条整移位，为什么具有统一的平方范数稳定性](42_cardinal_spline_fourier_gram_and_riesz_bounds.md)
43. [第四十三章　局部 B 样条的双对偶基为何具有指数衰减，怎样得到无限样条空间的正交投影](43_cardinal_spline_inverse_gram_exponential_duals_and_projection.md)

44. [第四十四章　无限等距节点上的样条插值为何可逆：中心基数 B 样条的采样符号与基本插值函数](44_centered_cardinal_spline_sampling_and_fundamental_interpolants.md)
45. [第四十五章　基本插值函数为何不只是通过整数点：周期矩、全阶多项式再现与一致误差](45_cardinal_interpolation_moments_polynomial_reproduction_and_error.md)

46. [第四十六章　均匀 B 样条的二尺度恒等式与嵌套闭空间](46_cardinal_bspline_dyadic_refinement_and_nested_spaces.md)
47. [第四十七章　怎样从样条细网格中提取正交细节：有限掩模与消失矩](47_cardinal_bspline_orthogonal_detail_mask_and_moments.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章由自然样条的最小弯曲性质构造三次平滑样条，第七章用矩阵谱解释平滑强度，并推导留一误差的精确公式。第八章用周期接缝改变最小弯曲的边界条件，第九章在均匀周期网格上给出插值误差和频率增益。后续可讨论非均匀惩罚和多维推广。

第十章证明 Hermite 段的单调性判据并用共享斜率拼接；第十一章建立张量积样条基、分向求解和两个一致误差界。

第十四章从贝塞尔控制点做不改形状的细分与弦误差估计；第十五章用 Bernstein 系数的变号和升阶核查交点。

第十六、十七章从正权重有理贝塞尔得到精确圆弧，再用齐次插结构造整圆 NURBS，并分别检查几何接缝与参数速度。

第二十章用保形插结证明低次样条配点全非负；第二十一章区分正向变差缩减、逆向交错残差最坏界和特定点值证书。

第二十二章从一次插结的像刻画精确删结；第二十三章用局部相容残差构造最优控制点改动与整段曲线的误差担保。

第二十六章为原结点下的保凸三次插值传播可行斜率范围；第二十七章判定何时能凸且一阶光滑地连接数据，并给出每区间至多一额外结点的构造。

第二十八章由二维双调和基本解及低阶矩消去构造有限能量核，证明全空间配对、条件正定与薄板最小弯曲插值。

第二十九章通过能量正交恢复二维平滑样条的有限系统，分离仿射与非仿射谱，精确计算有效自由度、误差取舍及留一预测。

第三十章由 Cardinal 卷积和差分恒等式区分系数平方惩罚、导数积分及边界；第三十一章用周期配点与差分的共同 Fourier 基求精确拟合增益、零模及固定空间频率的惩罚尺度。

第三十四章由周期 Sobolev 平滑的 Fourier 乘子推导一阶与二阶惩罚的显式空间核、周期化及正负性；第三十五章在白噪声坐标模型中证明积分平方风险、带宽选择、偏差饱和与有限频率块的同阶估计下界。

第三十六章从严格递增结点的 B 样条递推证明 Marsden 恒等式，构造 Greville 正采样 Schoenberg 算子及精确局部方差；第三十七章用局部二阶导数和仅三点函数值的差商分别构造二次重现拟插值，证明不依赖间距比的稳定常数、三阶误差和正权重二次精确性的限制。

第三十八章完整建立任意阶对称多重仿射极形式、Marsden 多项式系数、归一化仿射换元、Bernstein 凸混合及相邻极形式的导数差分；第三十九章从支撑内固定等距样本构造全次数重现局部拟插值、证明不依赖间距比的点值稳定和误差，并由非均匀基函数导数递推给出准均匀网格中各阶导数误差证书。

第四十章通过截断幂差商、插入差商恒等式和逐结点极限严格导出任意次数 B 样条（含重复结点）的保形插结；第四十一章由一般次数的相邻控制凸组合与满重读值建立全部有序配点矩阵的全非负性、变号缩减及正权有理样条的符号证书，并区分零子式与可逆性。

第四十二章以 cardinal B 样条卷积 Fourier 变换及周期 Gram 符号给实直线整移位的正 Riesz 界和有限重叠系数；第四十三章通过有限带宽 Neumann 级数证明逆 Gram 指数衰减，构造双正交 Riesz 基和精确 L² 投影，并计算一次样条逆系数。

第四十四章证明偶阶中心基数 B 样条采样符号的严格正性及 Laurent 倒数指数衰减，构造无限网格稳定基本插值函数与三次闭式反卷积；第四十五章由低阶 Fourier 零点和周期矩证明全阶多项式再现、任意均匀网格的 Taylor 一致误差和节点噪声界。

第四十六章由方盒卷积建立二尺度精确细化、Gram 恒等式及嵌套空间的稠密/零交集端点；第四十七章由两个频率分支的加权正交性构造紧支撑细节掩模、Riesz 分解及精确消失矩。
