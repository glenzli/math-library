# 自由概率

先处理一个可完全计算的例子，再建立自由概率的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [不交换的期望与矩](01_free_probability_foundations.md)
2. [非交叉配对与一个半圆分布的矩](02_semicircle_moments_via_pairings.md)
3. [怎样从前四个矩读出自由累积量](03_free_cumulants_low_orders.md)
4. [独立不交换时，什么混合矩一定消失](04_boxed_free_moment_centering.md)
5. [自由求和时，为什么平方范数像独立方差那样相加](05_free_quadratic_variance_growth.md)
6. [自由泊松矩与非交叉分拆](06_free_poisson_moments.md)
7. [哪些自由累积量能混在一起](07_mixed_free_cumulants_and_freeness.md)
8. [把自由求和变成函数相加](08_r_transform_and_free_convolution.md)
9. [柯西反演与自由泊松的密度](09_stieltjes_inversion_and_free_poisson_density.md)
10. [半圆自由卷积的次从属与谱隙](10_semicircular_convolution_subordination.md)
11. [两个自由量相乘，谁能与另一种颜色同桌](11_kreweras_complement_and_product_cumulants.md)
12. [把自由乘法的分拆表写成一次函数相乘](12_s_transform_and_multiplicative_convolution.md)
13. [自由求和以后，为什么极限是半圆而不是高斯](13_free_central_limit_and_moment_corrections.md)
14. [只留下一个小的自由角空间，为什么也会出现半圆](14_free_compression_and_small_trace_limits.md)

15. [两份谱相加，怎样在整个上半平面认出它](15_additive_subordination_fixed_points.md)
16. [两份谱各有一个原子，相加后还剩多少](16_free_convolution_atom_threshold.md)
17. [两个自由投影相乘，谱为什么不只是零和一](17_free_jacobi_law_of_two_projections.md)
18. [从同一条谱带读出两个投影的和、差和交换子](18_two_projection_blocks_and_spectral_pushforwards.md)
19. [自由分布能拆成任意多份吗](19_free_infinite_divisibility_and_fock_cumulants.md)
20. [怎样用一份正谱测度记下自由卷积半群](20_compact_free_levy_pairs_and_compound_poisson_limits.md)
21. [多型树的根测度与向量 Dyson 方程](21_typed_fock_trees_and_vector_dyson_equation.md)
22. [两种边权交替时，谱隙和边界原子从哪里来](22_alternating_jacobi_links_spectral_gap_and_boundary_atom.md)
23. [自由差商、共轭变量与原子障碍](23_free_difference_quotients_conjugate_variables_and_atoms.md)
24. [自由和的投影、Stam 不等式与半圆平滑](24_free_stam_projection_and_semicircular_smoothing.md)
25. [词的相乘，为什么会从两端消去相配的张量](25_semicircular_fock_wick_words_and_contractions.md)
26. [用一份独立半圆噪声，将每个张量等级按幂次缩小](26_free_mehler_semigroup_and_chaos_spectral_gap.md)
27. [参数一自由泊松的多次乘法卷积与 Fuss–Catalan 矩](27_fuss_catalan_multiplicative_powers_and_moment_growth.md)
28. [Fuss–Catalan 密度的三角参数与两种谱边缘](28_fuss_catalan_trigonometric_density_and_edge_asymptotics.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第七章证明自由性等价于混合累积量消失；第八章将这条规则转成 $R$ 变换加法，并构造自由卷积所需的 Hilbert 空间实现。第九章经柯西反演找出自由泊松的密度和零点原子；第十章证明半圆卷积的解析次从属，并确定对称两点输入的零点谱隙。第十一章以 Kreweras 补分拆求自由乘积累积量；第十二章以黑白平面树证明标量 $S$ 变换的乘法，计算正算子的自由乘法卷积。后续可进入更一般的解析次从属与随机矩阵极限。

第十三章由加法累积量推出自由中心极限与固定阶矩修正；第十四章算出自由压缩的累积量，连接小角空间与半圆。

第十五、十六章补上一般紧支撑自由加法的解析次从属与原子阈值：先在上半平面证明双反馈固定点的唯一性并接回局部反函数，再用边界缩放确定所有留在实轴上的点质量。

第十七章用乘法变换和实轴反演算出自由投影的 Jacobi 谱带与端点原子，区分全迹和角迹。第十八章先分出投影交空间，再从通用二维块把同一份谱推前到和、差与交换子。

第十九至二十二章连接 Fock 实现、自由卷积半群和有类型的树；第二十三、二十四章由自由差商进入自由 Fisher 信息。第二十五、二十六章在完整 Fock 空间中证明 Wick 词乘法、迹正交分解，并以第二份自由半圆变量的旋转压缩构造 Mehler 半群及谱隙。
