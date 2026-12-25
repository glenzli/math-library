# K 理论

有限维向量空间的稳定差只记录一个维数。若比较空间上的复向量丛，差元还能看见球面拼接与胞腔附着留下的类。对环上的投射模，同样的直和构造给出代数 $K_0$，而可逆矩阵的稳定类将代数 $K_1$ 与局部化联系起来。

## 正文

1. [直和、交换幺半群与 Grothendieck 群](01_commutative_monoids_and_grothendieck_groups.md)
2. [向量丛与稳定同构类](02_vector_bundles_and_stable_classes.md)
3. [虚向量丛的秩与行列式](03_determinant_of_virtual_bundles.md)
4. [带基点空间的约化 K 群](04_reduced_k_group_of_pointed_spaces.md)
5. [约化 K 群的拉回与基点变换](05_split_reduced_k_functoriality.md)
6. [有限投射模与代数 K₀](06_projective_modules_and_algebraic_k_zero.md)
7. [有限投射分解与 G₀](07_finite_resolutions_and_g_zero.md)

8. [代数 K₀ 的幂零不变性](08_nilpotent_invariance_of_algebraic_k_zero.md)
9. [有限长度环上的 G₀ 与 Cartan 映射](09_finite_length_rings_and_cartan_map.md)
10. [代数 K₁ 与稳定初等矩阵](10_algebraic_k_one_and_elementary_matrices.md)
11. [幂零约化下的 K₁ 与相对行列式](11_nilpotent_reduction_and_k_one_determinant.md)
12. [向量丛的同伦不变性与圆周拼接](12_bundle_homotopy_and_circle_clutching.md)
13. [二、三维球面的复向量丛与 K 环](13_complex_sphere_clutching_and_k_ring.md)
14. [四维球面的复丛，为什么行列式再也不够](14_four_sphere_clutching_and_stable_unitary_index.md)
15. [四元数 Hopf 丛怎样给出四维球面的 K 环](15_quaternionic_hopf_bundle_and_four_sphere_k_ring.md)
16. [复射影空间的 K 环：一条线丛产生所有次数](16_projective_space_and_integral_k_ring.md)
17. [复线丛的 Thom 类与透镜空间的整数挠元](17_line_thom_classes_and_lens_space_k_theory.md)
18. [先把丛拆成线：分裂原理与整数 Adams 运算](18_splitting_principle_and_integral_adams_operations.md)
19. [把 K 类按次数分开：Chern 特征标与 Adams 特征空间](19_rational_chern_character_and_adams_eigenspaces.md)
20. [复向量丛的 Koszul Thom 类与球面丛](20_complex_thom_koszul_and_sphere_gysin.md)
21. [射影丛 K 环与 Hirzebruch 曲面的整数区别](21_projective_bundle_ring_and_hirzebruch_surfaces.md)
22. [等变向量丛为何在一个圆盘上仍能记住权](22_equivariant_bundles_orbits_and_weight_restriction.md)
23. [射影直线的两个固定点如何夹住一个等变 K 类](23_equivariant_projective_line_two_fixed_points_and_localization.md)
24. [射影空间的固定点数据，怎样逐个插回整数 K 环](24_equivariant_projective_space_and_newton_restriction.md)
25. [逐边都能对上，什么时候就能拼成一个等变 K 类](25_equivariant_edge_congruences_and_coprime_weights.md)
26. [等变射影线丛的上同调，为什么能由单项式权重读出](26_equivariant_projective_line_bundle_cech_cohomology.md)
27. [固定点分式怎样精确给出 Euler 特征标与整数配对](27_projective_fixed_point_euler_character_and_perfect_pairing.md)
28. [射影空间的对角线，为什么会给出整数对偶基](28_projective_diagonal_koszul_and_euler_dual_bases.md)
29. [一个 Euler 多项式，怎样读回射影空间的整数 K 类](29_integer_valued_euler_polynomials_and_finite_differences.md)
30. [截去负 Fourier 次数后，为什么会留下绕数](30_hardy_toeplitz_operators_and_scalar_winding_index.md)
31. [矩阵 Toeplitz 指数怎样记住赤道拼接](31_matrix_toeplitz_extension_and_sphere_clutching.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

读向量丛及拼接时会用到线性代数和基本群。代数部分要求熟悉模、直和、正合列；拓扑部分从第五章的闭子空间商接到第十六章的 CW 对、悬挂和连接映射。可回查[模与呈示](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/abstract-algebra/09_modules_and_presentations.md)、[CW 复形与同伦延拓](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/algebraic-topology/04_cw_complexes_and_cofibrations.md)与[广义同调的余纤维列](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/algebraic-topology/16_generalized_homology_and_ahss.md)。

第八章由幂等元提升证明代数 K₀ 的幂零不变性。第九章将有限长度环的 Cartan 映射逐局部分量化为乘法。第十章从稳定初等矩阵进入代数 K₁，再用 Quillen 局部化解释离散赋值环的赋值为何是连接同态。第十一章比较幂零约化的矩阵提升、相对单位与行列式。

第十二章用投影比较证明向量丛的同伦不变性并计算圆周的 K 群；第十三章用赤道拼接的行列式绕数计算二球面 K 环和三球面复 K 群。

第十六章从两种锥压缩构造连接，用 Bott 周期性得到成对空间的两周期长正合列。一次次数附着给出挠类，再用球面生成元校准复射影空间的整数 K 环。第十七章用复线丛的 Thom 类求透镜空间的整数挠群。

第十八章从射影丛的胞腔比较得到分裂原理，构造外幂给出的整数 Adams 运算；第十九章证明 Chern 特征标的有限 CW 有理比较，并逐次计算 Adams 的特征空间和无法整对角化的例子。

第二十章将线丛的 Thom 构造扩展到任意复秩，以 Koszul 外幂与圆球丛正合列算出新的整数挠元；第二十一章从重言子线写出射影丛的环关系，比较同样加法群上的不同整数乘法。

第二十二章由轨道稳定子和等变平移计算表示环与圆盘向量丛；第二十三章用两个固定点和圆周拼接求等变射影直线的整数 K 环、局部化与忘却作用。第二十四、二十五章推广到等变射影空间，区分 Newton 插值、边同余与高阶整性；第二十六、二十七章直接计算线丛的 Čech 权重上同调和 Euler 特征标，证明固定点分式的整性及其在整数 K 环上的完美配对。

第二十八章从对角线的 Koszul 复形写出整 Euler 对偶基；第二十九章忘掉等变权，用整数有限差分在虚丛与整数值 Euler 多项式之间往返。

第三十章用 Hardy 压缩和局部 Poisson 核读出 Toeplitz 指数；第三十一章转向矩阵赤道拼接，计算解析指数与球面虚丛的对应，以及紧扰动下的可逆提升障碍。

第十章给出了非负次代数 $K$ 群的定义，并用外部定理得到第一个局部化算例。高阶局部化的证明与更多代数计算可从 [Weibel, The K-book, Chapters IV–V](https://sites.math.rutgers.edu/~weibel/Kbook.html)继续阅读。
