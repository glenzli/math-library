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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章由自然样条的最小弯曲性质构造三次平滑样条，第七章用矩阵谱解释平滑强度，并推导留一误差的精确公式。第八章用周期接缝改变最小弯曲的边界条件，第九章在均匀周期网格上给出插值误差和频率增益。后续可讨论非均匀惩罚和多维推广。

第十章证明 Hermite 段的单调性判据并用共享斜率拼接；第十一章建立张量积样条基、分向求解和两个一致误差界。

第十四章从贝塞尔控制点做不改形状的细分与弦误差估计；第十五章用 Bernstein 系数的变号和升阶核查交点。

第十六、十七章从正权重有理贝塞尔得到精确圆弧，再用齐次插结构造整圆 NURBS，并分别检查几何接缝与参数速度。
