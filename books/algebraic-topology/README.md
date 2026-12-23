# 代数拓扑与同伦论

从具体空间、连续映射和路径出发，建立可以计算的同伦不变量。前半从圆与图的基本群走到覆盖空间、胞腔复形与奇异链，并在一个显式二维链上算出环面的整系数上同调环。后半利用纤维化、单纯集、悬挂与谱，将计算推进到稳定同伦和广义同调。

开始阅读时需熟悉子空间、积空间、不交并与商拓扑，以及群和群同态。关于参数区间，使用闭区间与闭正方形的紧致性。粘贴引理、商映射与参数区间相乘的结论，以及用于路径细分的紧致性引理，都在用到时证明。

## 已写章节

1. [同伦与变形收缩](01_homotopy_and_deformation_retracts.md)
2. [基本群与 van Kampen 定理](02_fundamental_group_and_van_kampen.md)
3. [覆盖空间](03_covering_spaces.md)
4. [CW 复形与余纤维化](04_cw_complexes_and_cofibrations.md)
5. [奇异同调](05_singular_homology.md)
6. [相对同调与切除](06_relative_homology_and_excision.md)
7. [胞腔同调](07_cellular_homology.md)
8. [上同调、系数与杯积](08_cohomology_and_products.md)
9. [流形定向与对偶](09_orientation_and_duality.md)
10. [高阶同伦群与纤维列](10_higher_homotopy_and_fibrations.md)
11. [Whitehead、Hurewicz 与 Postnikov 塔](11_whitehead_hurewicz_and_postnikov.md)
12. [纤维化的同调计算](12_serre_spectral_sequence.md)
13. [单纯集与几何实现](13_simplicial_sets_and_realization.md)
14. [同伦拉回与同伦推出](14_homotopy_limits_and_colimits.md)
15. [悬挂、稳定化与谱](15_suspension_and_spectra.md)
16. [广义同调与 Atiyah–Hirzebruch 谱序列](16_generalized_homology_and_ahss.md)
17. [绕一圈再还回去：局部系数与等变胞腔链](17_local_coefficients_and_equivariant_cellular_chains.md)
18. [走一圈会翻面：实射影空间的扭曲同调](18_projective_space_and_twisted_orientation_homology.md)
19. [一条链在有限覆盖上有几份，怎样把它们一起提上去](19_finite_covering_transfer_and_homology.md)
20. [覆盖的同调可取不变量，上同调的乘法也一样吗](20_transfer_projection_formula_and_invariant_cohomology_rings.md)
21. [两次杯积都为零，还能从原来的上链读出什么](21_triple_massey_products_and_formality_obstructions.md)
22. [一根拧起来的圆纤维，怎样留下一个非零三重积](22_heisenberg_nilmanifold_de_rham_and_nonformality.md)
23. [走过一条翻面的路，对偶胞腔的系数怎么记](23_orientation_local_system_and_equivariant_dual_cells.md)
24. [整数上同调的挠元之间也能配对](24_bockstein_linking_pairing_and_boundary_intersection.md)
25. [模二上能闭合的上链，为什么换成模四就可能露出障碍](25_mod_two_bockstein_and_projective_cohomology.md)
26. [悬挂以后杯积已经消失，平方运算还能认出什么](26_steenrod_squares_and_stable_hopf_obstruction.md)
27. [整数 Hopf 不变量与 Whitehead 平方](27_integer_hopf_invariant_and_whitehead_square.md)
28. [Adem 关系怎样逼出 Hopf 不变量的偶性](28_adem_relation_and_hopf_invariant_parity.md)
29. [Sullivan 极小模型：从球面和射影空间算起](29_sullivan_minimal_models_of_spheres_and_projective_spaces.md)
30. [两个球面的楔和：平方关系之上的关系](30_wedge_of_spheres_and_low_rational_homotopy.md)
31. [球面束的 Euler 类怎样进入长正合列](31_thom_class_euler_class_and_integral_gysin_sequence.md)
32. [透镜空间的整数挠元和模二杯平方](32_lens_spaces_cohomology_and_bockstein_multiplication.md)

第十七章用提升到普遍覆盖的胞腔链计算局部系数，第十八章在实射影空间上比较普通整系数、符号系数与定向局部系数。

每章先给可以沿公式检查的例子，最后附有习题。普通 Markdown 阅读可以进入[习题解答](SOLUTIONS.md)，Markdown Book 可在题目与解答之间直接跳转。

## 延伸阅读

圆的基本群还有一条从同伦类型论出发的计算路线。该路线从依赖类型中的路径和传输构造整数坐标，适合在掌握第二章的路径计算之后阅读。 [《同伦类型论与单值基础》第十一章](https://github.com/glenzli/stochastic-parrot-lectures/blob/5db855746aa930cc445d0af84906a403d64dccff/books/homotopy-type-theory/11_fundamental_group_and_coverings.md)

第二十一、二十二章从上链定义三重 Massey 积，逐项核对不定性，再用圆纤维平均计算 Heisenberg 幂零流形的实 de Rham 代数与非形式性。

第二十三章在覆盖上计算对偶胞腔的定向翻转，用局部系数证明闭组合流形的整系数对偶；第二十四章从 Bockstein 求出挠链接配对，把四维内部的整数交叉矩阵化为三维边界上的小数配对。

第二十五章经模四提升计算模二 Bockstein 和实射影空间的杯幂；第二十六章用 Steenrod 平方计算射影空间，并检验 Hopf 附着在悬挂后仍不能被普通的上同调环识别。

第二十七章用映射锥的整杯平方计算 Hopf 不变量、Whitehead 平方和复、四元 Hopf 映射；第二十八章将 Adem 关系与两胞腔的次数间隙结合，证明非二幂维数中的偶性障碍，并明确它不是 Adams 全定理。

第二十九章引入有理多项式形式和 Sullivan 极小模型的精确输入，逐生成元实现球面及射影空间；第三十章在两个二球面的楔和上找出二次关系与下一层代数制约，并核对有理 Whitehead 方向。

第三十一章从定向圆盘对粘出 Thom 类，经 Euler 乘法得到整数 Gysin 列；第三十二章计算标准透镜空间的整系数挠杯幂，并用模四提升辨认模二的一次类平方。
