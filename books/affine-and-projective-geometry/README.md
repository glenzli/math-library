# 仿射与射影几何

从平行线和重心坐标进入射影平面，再用线束刻画圆锥曲线的切线、极性和仿射类型。接下来研究双曲模型、二次曲面、直线的关联和高维子空间，最后回到基本公理，比较不同底域的共线变换与有限平面。开读需要二元方程、实线性空间和行列式。有限域章节会用到素域、多项式取商及 Frobenius 自同构，可参看《抽象代数》第七章。

当前版本为扩写中的阶段稿。

## 正文

1. [仿射子空间、平行与重心坐标](01_affine_lines_and_barycentric_coordinates.md)
2. [实射影平面的齐次坐标](02_projective_points_and_lines.md)
3. [交比与射影不变量](03_cross_ratio_and_projective_invariance.md)
4. [射影平面的点线对偶](04_projective_duality_in_plane.md)
5. [点列、线束与对偶对应](05_pencils_and_duality.md)
6. [圆锥曲线的切线与极性](06_conics_tangents_and_polarity.md)
7. [圆锥曲线的参数与仿射类型](07_conic_parametrization_and_affine_types.md)
8. [四点的圆锥曲线束与五点的唯一性](08_conic_pencils_and_five_point_determination.md)
9. [Pascal 直线与 Brianchon 共点](09_pascal_converse_and_brianchon_duality.md)
10. [保留圆锥曲线的射影变换](10_conic_stabilizers_and_polar_geometry.md)
11. [交比与 Klein 圆盘](11_cross_ratio_and_the_klein_disk.md)
12. [保住角度：Poincaré 圆盘与上半平面](12_poincare_disk_and_half_plane_models.md)
13. [双曲垂足与双曲三角形的余弦律](13_hyperbolic_perpendiculars_and_cosine_rule.md)
14. [同样是二次曲面，为什么有的能容纳直线](14_real_projective_quadrics_and_hyperplane_sections.md)
15. [马鞍面的两族直线，和它们为何不能混搭](15_split_quadric_rulings_and_segre_model.md)
16. [Plücker 线坐标与 Klein 二次曲面](16_plucker_line_coordinates_and_klein_quadric.md)
17. [四条异面直线的共同截线](17_transversals_of_four_skew_lines.md)
18. [三条连线共点，为什么三对交点共线](18_desargues_and_pappus_incidence.md)
19. [只把直线送到直线，能否认出一个矩阵](19_real_projective_collineations.md)
20. [有限射影平面有多少点和线](20_finite_projective_planes_coordinates_and_incidence.md)
21. [有限平面里不让三点排成一线](21_finite_projective_arcs_conics_and_hyperovals.md)
22. [有理正规曲线：高维里的点、方程和接触阶](22_rational_normal_curves_hankel_minors_and_osculation.md)
23. [二元齐次式的幂分解：为什么切线极限不等于割线分解](23_binary_forms_apolarity_and_secant_ranks.md)
24. [两张中心投影为什么只留下一条配对直线](24_two_view_epipolar_geometry_and_exact_triangulation.md)
25. [从秩二关系重建相机，平面又为什么会让它不唯一](25_projective_camera_pairs_and_planar_degeneracy.md)
26. [切超平面怎样组成一个带奇点的判别超曲面](26_rational_normal_duals_and_discriminant_singularities.md)
27. [割线簇的切超平面，为什么要求成对出现的重根](27_secant_tangent_spans_and_multiple_double_root_duals.md)
28. [把子空间写成坐标图与 Plücker 关系](28_grassmann_charts_and_general_plucker_relations.md)
29. [一个相交条件如何产生 Schubert 奇点](29_schubert_subspace_incidence_and_singular_loci.md)
30. [子空间之间的射影直线，为何只有两种极大延伸](30_grassmann_adjacency_and_maximal_linear_families.md)
31. [只知道哪两条直线相交，还能找回点、平面和坐标吗](31_projective_three_space_from_its_line_incidence.md)
32. [右主元怎样给出 Schubert 胞腔与它们的闭包](32_grassmann_schubert_echelon_cells_and_closures.md)
33. [Plücker 超平面怎样把一个 Schubert 簇切成重数一的边界](33_plucker_boundary_multiplicities_and_schubert_degrees.md)
34. [Grassmannian 的切超平面，为什么要找交替形式的核](34_grassmann_two_plane_dual_and_pfaffian_contact_loci.md)
35. [剥去不退化的交替块，Pfaffian 的奇点还剩什么](35_skew_schur_complements_and_pfaffian_singularities.md)
36. [只用尺子画六条边，怎样找出调和共轭点](36_harmonic_quadrangles_and_chord_polarity.md)
37. [同一条直线截一束圆锥曲线，两个交点为何总成对](37_desargues_involution_of_a_conic_pencil.md)

38. [两条圆锥曲线的三个退化成员，为何会给出共同的自极三角形](38_conic_pencil_generalized_eigenvalues_and_self_polar_triangle.md)
39. [圆锥曲线有四个公共点，是否也一定有四条实公切线](39_dual_conic_common_tangents_and_real_spectrum.md)

40. [两张高维二次曲面的公共交是否光滑，为什么由束的判别根决定](40_quadrics_pencil_discriminant_and_smooth_base_intersection.md)
41. [两张二次超曲面的交为什么恰有那么多极大线性空间](41_two_quadrics_maximal_linear_spaces_and_sign_configurations.md)

42. [把交比放进任意有界凸域，为什么仍得到一套完整的度量](42_hilbert_cross_ratio_support_metric_and_completeness.md)
43. [为什么一块开单形的射影交比距离会变成对数坐标中的范数](43_hilbert_simplex_variation_norm_and_geodesics.md)
44. [换了底域，共线变换还由矩阵决定吗](44_semilinear_collineations_and_affine_completion.md)
45. [九阶平面里，透视三角形为何失去透视轴](45_parallel_classes_and_a_non_desarguesian_plane.md)
46. [奇阶平面里的卵形怎样从切线长成圆锥曲线](46_tangent_lemma_and_finite_ovals.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第 8 章以四点圆锥曲线束证明五点唯一性；第 9 章用六点的 Pascal 判据及其对偶构造直线、切线与共点。第 10 章用参数直线描述圆锥曲线的稳定子，并以极线分辨内外；第 11 章由交比定义 Klein 圆盘的距离，证明其三角不等式及等距变换分类。第 12 章把同一度量写成保角圆盘和上半平面坐标，第 13 章用双曲面上的投影求垂足，并导出三角形的余弦律。第 14、15 章从实二次式的正负指数读出超平面截面和线性子空间，再用秩一矩阵解释分裂二次曲面的两族母线。

第十八章由秩一改动证明 Desargues 的中心与透视轴，用差向量给出 Pappus 的另一证明；第十九章用有序标架与斜线重建实数的加乘，证明实射影平面上的共线双射来自矩阵。

第二十六章由有理正规曲线的切超平面构造二元型判别超曲面，并用分根坐标识别其奇点；第二十七章沿点和权重微分求高阶割线簇的切空间与平方因子对偶。

第三十章由相交维数辨认 Grassmannian 内的射影直线和两种极大线性族；第三十一章反过来从直线相交恢复实射影三空间中的点、平面与线性变换。

第三十二章用右主元和一参数退化证明复 Grassmann 的 Schubert 胞腔闭包；第三十三章在相邻主元图上读出超平面的重数，并把 Plücker 次数化成逐格计数。

第三十四章把 Grassmannian 的切超平面化为交替形式的核条件并辨认 Pfaffian 对偶；第三十五章用斜对称 Schur 补作显式局部秩分层与奇点截面。

第三十八章由简单广义谱同时对角化圆锥曲线束，建立退化成员奇点和共同自极三角形；第三十九章以对偶二次式计算四条复公切线，并由平方比例、非实谱的实块区分实公共点与公切线数目。

第四十、四十一章以判别根导数和各向同性核证明高维双二次完全交的光滑性判据，再由 Lagrange 插值权和循环向量分类偶维射影空间中双二次交的最大线性空间，得到全部交维数和十六直线交接图。

第四十二、四十三章把 Klein 圆盘的交比距离推广至任意有界凸域，用支撑函数证明三角不等式、严格凸唯一测地与完备性，再以面函数对数坐标识别单形的完整变差范数模型、多面体的非满射嵌入及无穷小长度。

接着读第十九章的实标架证明，可以直接去第四十四章看同一构造怎样恢复一般底域的加法和乘法，以及半线性变换对交比的作用。第二十章留下的有限平面问题在第四十五章得到一个明确的反例。第四十六章承接第二十一章对有限弧大小的计算，从切线恢复奇阶坐标平面的卵形方程。
