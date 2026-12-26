# 验证数值计算

本书从具体例子进入验证数值计算，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [由残差和收缩系数认证线性解](01_introduction_to_verified_numerics.md)
2. [怎样用区间和导数确认根真的在里面](02_interval_root_enclosure.md)
3. [为什么残差很小也可能离解很远](03_condition_number_vs_residual.md)
4. [用 Krawczyk 盒围住非线性方程组的根](04_krawczyk_boxes_for_nonlinear_systems.md)
5. [把定积分围在可核对的区间里](05_certified_quadrature_and_refinement.md)
6. [用近似轨迹和方程缺陷围住初值解](06_picard_tubes_and_defect_bounds.md)
7. [特征对残差、谱隔离与误差界](07_symmetric_eigenpair_residual_bounds.md)
8. [Sturm 计数与认证二分](08_sturm_counts_and_certified_bisection.md)
9. [几根方向贴得太近，怎样验证整个谱团](09_cluster_subspace_residual_certificates.md)
10. [当内积也变了，怎样给广义特征值点数](10_definite_pencils_and_inertia_certificates.md)

11. [逐分量线性围界：一行放大，整个系统仍可收缩](11_componentwise_linear_enclosures_and_weighted_bounds.md)
12. [非精确迭代修正：误差如何积累，最后怎样验收](12_inexact_refinement_and_fresh_residual_certificates.md)
13. [矩阵指数算出来之后，怎样给每次平方留误差预算](13_certified_exponential_and_scaling_squaring.md)
14. [一个能量矩阵，怎样认证所有时刻的衰减](14_lyapunov_residuals_and_uniform_decay_certificates.md)
15. [Bernstein 凸包围栏与细分二阶收紧](15_bernstein_convex_hull_and_subdivision_bounds.md)
16. [开区间 Descartes 变号与有理实根隔离](16_bernstein_descartes_and_rational_root_isolation.md)
17. [圆周优项与复根的统一误差证书](17_rouche_root_disks_and_uniform_coefficient_certificates.md)
18. [Bernstein 半平面围栏与多边形绕数](18_bernstein_boundary_enclosures_and_polygon_winding.md)
19. [每对盒面符号相反，怎样证明盒里真有一个根](19_poincare_miranda_face_sign_root_certificates.md)
20. [盒里有根以后，怎样确定没有第二根](20_symmetric_jacobian_bounds_and_unique_root_residuals.md)
21. [不只验一个根：怎样把整个参数区间围进一根管](21_verified_parameter_tubes_and_tangent_predictors.md)
22. [两根验证管怎么接成一支解，折点该换哪一个参数](22_gluing_certified_branches_and_bordered_folds.md)
23. [Gauss 与 Simpson 的四阶有符号求积证书](23_signed_gauss_simpson_quadrature_certificates.md)
24. [可积端点奇性的换元与尾部证书](24_integrable_endpoint_singularities_and_validated_quadrature.md)

25. [第二十五章　周期函数的梯形求积为何可能有指数级精度，但仍需要解析性证书](25_periodic_analytic_trapezoidal_and_alias_certificates.md)
26. [第二十六章　普通区间没有周期接缝，怎样仍然利用复解析性认证快速求积](26_bernstein_ellipse_clenshaw_curtis_error_bounds.md)

27. [第二十七章　近似 Cholesky 因子已经有了，怎样认证正定性和对数行列式的误差](27_positive_logdet_factor_residual_trace_certificates.md)
28. [第二十八章　对大正定矩阵只改变几个方向时，怎样把行列式与正定性证书缩到小矩阵](28_low_rank_logdet_updates_and_small_matrix_certificates.md)

29. [第二十九章　用有限交错点证明一个多项式已达到全区间最优一致逼近](29_polynomial_minimax_alternation_and_divided_difference_duality.md)
30. [第三十章　交错点怎样逐次提高严格下界，以及怎样补上全区间的误差上界](30_remez_exchange_and_global_uniform_error_brackets.md)

31. [第三十一章　多项式插值到底能放大多少数据误差，为什么 Chebyshev 节点使增长仅为对数阶](31_interpolation_lebesgue_norm_and_lobatto_logarithmic_bound.md)
32. [第三十二章　重心插值为什么可以只计算一个商，权重近似又如何影响结果和误差证书](32_barycentric_interpolation_and_weight_data_error_certificates.md)

33. [第三十三章　多项式在端点能变化得多快：Bernstein 与 Markov 导数界的直接证明](33_sharp_bernstein_markov_polynomial_derivative_bounds.md)
34. [第三十四章　只检查有限个 Chebyshev 角节点，怎样认证全区间的误差](34_chebyshev_angle_norming_mesh_and_residual_bounds.md)

35. [第三十五章　严格正的多项式能否最终取得全正 Bernstein 系数：升阶恒等式与显式证书预算](35_bernstein_degree_elevation_and_strict_positivity_certificates.md)
36. [第三十六章　区间上非负的多项式能否总写成平方证书：三角因式分解与 Markov–Lukács 表示](36_interval_nonnegative_polynomial_square_factorization.md)

37. [第三十七章　多变量盒域的 Bernstein 系数：用有限总体碰撞控制升阶误差](37_tensor_bernstein_coefficients_and_box_positivity.md)
38. [第三十八章　单纯形上的 Bernstein 系数与齐次多项式的 Pólya 正性](38_simplex_bernstein_and_homogeneous_polya_positivity.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七、八章转到实对称矩阵的特征值：先用残差和隔离区间界住误差，再对三对角矩阵用严格计数和二分证明区间里到底有哪几个特征值。

第九章改为认证整个谱团的子空间与 Ritz 谱；第十章在先验证质量矩阵正定后，利用移位惯性认证广义特征值数目。

第十一章用加权坐标和逐分量传播围住线性解；第十二章分开估计每次修正的运算误差与最后一次可独立核对的残差。

第十七章用严格的圆周比较认证复根与系数扰动；第十八章用 Bernstein 半平面围栏和有向交叉数认证多边形内部根数。

第十九章用 Poincaré–Miranda 盒面符号和区间细分认证多元根的存在；第二十章用 Jacobian 对称下界认证唯一性和残差距离界。

第二十一章验证带参数的整根解管与切线预测误差；第二十二章以重叠根证据接起分支，并通过增广坐标跨过参数折点。

第二十五章由周期 Fourier 混叠、复解析条带及 Poisson 核明确样例推导指数求积证书，区分采样一致与先验范数验证；第二十六章由 Bernstein 椭圆、离散余弦正交及 Clenshaw–Curtis 正权证明普通区间的解析余项和读数舍入包围。

第二十七章用归一化三角因子残差认证正定性与对数行列式，借迹及 Frobenius 平方建立两侧界和三阶余量；第二十八章将正负低秩更新化为小矩阵的正定与对数行列式证书，并用真实方程残差围界所需 Gram 项。

第二十九章从差商消去与符号分隔多项式完整证明一致多项式逼近的 Chebyshev 交错充要条件、唯一性及有限节点对偶最大值；第三十章构造等幅线性系统、证明保交错交换严格提高下界，并结合读数包围、导数覆盖与凸函数显式解建立全区间最优性间隙证书。

第三十一章以 Lebesgue 常数刻画插值数据的精确最坏放大、最佳近似和解析截断误差，并从偶圆周三角核证明 Lobatto 点的显式对数界；第三十二章严格推导两种重心公式及 Lobatto 权、分母非零证书、数据与权重同时扰动的统一界，并区分节点移动与实数运算误差。

第三十三章分别以严格三角比较的零点计数和 Chebyshev 极值节点 Lagrange 导数符号证明锐 Bernstein–Markov 导数界；第三十四章由反余弦 Lipschitz 性建立 Chebyshev 角网格余弦范数证书，明确节点误差、全区间符号及非多项式残差控制。

第三十五章证明 Bernstein 升阶围栏的统一网格误差、严格正性有限证书预算及内部零的本质障碍；第三十六章由实偶非负三角多项式的共轭倒数根配对证明 Fejér–Riesz 因子及 Markov–Lukács 区间非负的带权平方精确表示。

第三十七章以有限总体碰撞耦合建立纯多元盒域 Bernstein 系数与网格值的统一误差、极值围栏和严格正性；第三十八章在单纯形齐次 Bernstein 基中推广近似并证明 Pólya 严格正系数结果及预算。
