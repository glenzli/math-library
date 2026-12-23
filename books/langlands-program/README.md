# Langlands 纲领入门

用小的互反现象理解数论如何寻找同一结构的不同表示。

当前版本为扩写中的阶段稿。

## 正文

1. [二次互反律与特征标](01_reciprocity_and_characters.md)
2. [群的表示与特征标](02_representations_and_characters.md)
3. [不变子空间与有限群表示](03_finite_representations_and_invariant_subspaces.md)
4. [Schur 引理与有限群特征标正交](04_schur_lemma_and_characters.md)
5. [有限阿贝尔群与一维角色](05_finite_abelian_representations.md)
6. [赋值与形式局部域的入门例子](06_valuations_and_formal_local_fields.md)
7. [形式局部域的度量完备性](07_completion_of_formal_laurent_series.md)
8. [上半平面与分式线性变换](08_upper_half_plane_and_fractional_transformations.md)
9. [模形式的变换律与尖点坐标](09_modular_weight_and_cusp_coordinate.md)
10. [格点 Eisenstein 级数](10_eisenstein_series_absolute_convergence.md)
11. [高斯整数与两平方和](11_gaussian_integers_and_two_squares.md)
12. [高斯格子的 theta 级数与 Euler 因子](12_gaussian_theta_and_euler_factors.md)
13. [Hecke 算子与系数乘法](13_hecke_operators_and_coefficients.md)
14. [特征模形式与整体 L 级数](14_eigenforms_and_l_series.md)
15. [Frobenius 置换与 Artin 局部因子](15_frobenius_and_artin_local_factors.md)
16. [类群 theta 级数与一个三次式的模形式](16_class_group_theta_and_the_cubic.md)
17. [把上半平面折到一小块：基本域与稳定子](17_modular_fundamental_domain_and_elliptic_stabilizers.md)
18. [从一段圆弧数零点：一级模形式的分次结构](18_valence_formula_and_level_one_modular_forms.md)
19. [把一次 Hecke 求和搬到内积的另一侧](19_petersson_inner_product_and_self_adjoint_hecke.md)
20. [从一张二阶矩阵求出共同特征形式](20_orthogonal_hecke_eigenbasis_and_weight_twenty_four.md)
21. [提高到素数级以后，为什么要看两个尖点](21_prime_level_cusps_and_widths.md)
22. [同一条旧形式升到素数级以后，局部二次式还在吗](22_prime_level_oldforms_and_up.md)
23. [从二维格的包含关系长出一棵树](23_bruhat_tits_lattice_tree_and_cartan_decomposition.md)
24. [把树上的邻居求和变成球形 Hecke 代数](24_spherical_hecke_and_rank_one_satake_parameters.md)
25. [把树上的参数实现在一个局部表示中](25_unramified_principal_series_and_spherical_vectors.md)
26. [局部 Whittaker 系数为什么给出完整的 Euler 因子](26_spherical_whittaker_recursion_and_local_zeta.md)
27. [删去常值函数以后：Steinberg 表示](27_steinberg_as_projective_line_quotient.md)
28. [固定一条边以后：两张 Iwahori–Hecke 矩阵](28_iwahori_invariants_and_two_hecke_matrices.md)
29. [实主级数：圆周上的升降与断点](29_real_principal_series_and_k_type_breaks.md)
30. [全纯离散级数：单侧权在圆盘里是什么](30_holomorphic_discrete_series_and_disk_model.md)
31. [全纯离散级数的正频率模型](31_fourier_laplace_and_positive_frequency_discrete_series.md)
32. [实处 Whittaker 函数怎样给出 Gamma 因子](32_archimedean_whittaker_and_gamma_integrals.md)
33. [Poincaré 级数怎样表示尖点形式的系数泛函](33_poincare_series_and_petersson_coefficient_functionals.md)
34. [Rankin–Selberg 展开与 Petersson 范数的留数](34_rankin_selberg_unfolding_and_petersson_norm_residue.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

先修依次连接《抽象代数》《线性代数》、后续模形式、表示论与《交换代数与代数几何》《层论与层上同调》。

第十七、十八章回到全模群的几何入口：从基本域的边界识别到模形式数零公式，并据此严格计算一级模形式的维数与分次代数。

第十九、二十章从换元法证明 Hecke 算子的自伴性，并在权二十四上实际算出共同特征基。

第二十一、二十二章转向素数级的两个尖点，并在旧空间上直接算出 $U_p$ 与 Fricke 算子的矩阵。

第二十三、二十四章从局部域二维格构造 Bruhat–Tits 树，以距离求和证明球形 Hecke 递推，再由归一化谱参数读出二次形式因子。

第二十五、二十六章把这些参数实现在未分歧主级数的球形向量上，再由 Whittaker 递推和局部 ζ 积分得到完整的二次 Euler 因子。

第二十七、二十八章从射影直线上的函数构造不分裂的 Steinberg 商，再用固定有向边的两个双陪集算子分开局部根。

第二十九章切换到实处，在圆周紧模型中计算两条升降系数及主级数的断点；第三十章把正负单侧分量建成圆盘上的酉离散级数，并计算最低权矩阵系数的平方积分。

第三十一章把圆盘模型经 Fourier–Laplace 变换等距搬到正频率半轴；第三十二章用点值读出最低权 Whittaker 函数，计算局部 Gamma 积分与高权有限修正。

第三十三章用 Poincaré 级数和展开积分表示尖点形式的系数泛函；第三十四章证明古典 Rankin–Selberg 展开，并在正规化 Dirichlet 级数的留数中读出 Petersson 内积。

下一批章节依学科主线安排如下。

1. 域扩张和 Galois 群
2. 代数整数和局部-整体
3. 复分析与模形式先修
4. 自守形式与自守表示
5. 局部互反与整体互反
6. 几何 Langlands 的对象与现代成果
