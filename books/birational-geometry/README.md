# 双有理几何

从平面曲线的切方向与严格变换出发，理解理想爆破如何提升映射，再用二次 Cremona 变换把三点爆破和三条边的收缩放进同一张图。

当前版本为扩写中的阶段稿。

## 正文

1. [把平面原点展开成一条射影直线](01_introduction_to_birational_geometry.md)
2. [平面曲线抬开以后如何分开两支](02_blow_up_strict_transform.md)
3. [尖点变光滑以后为什么还要再吹起](03_blowup_sequential_embedded_curve.md)
4. [为什么本来相切的两条分支吹起后更容易分开](04_transverse_branches_blowup.md)
5. [吹起例外曲线的法丛](05_exceptional_divisor_normal_bundle.md)
6. [理想的爆破与唯一提升](06_ideal_blowups_and_universal_property.md)
7. [把二次 Cremona 变换解成两个投影](07_quadratic_cremona_and_its_resolution.md)

8. [点爆破怎样改写典范除子](08_canonical_divisors_and_point_blowups.md)
9. [总拉回与严格变换的交数](09_intersection_pairing_on_blowups.md)
10. [Hirzebruch 曲面的截面与交数](10_hirzebruch_surfaces_sections_and_intersection.md)
11. [直线族的初等变换](11_elementary_transformations_of_ruled_surfaces.md)
12. [曲线的正规化、导理想与半群缺口](12_curve_normalization_conductor_and_semigroup_gaps.md)
13. [平面曲线的算术亏格与正规化差额](13_arithmetic_genus_and_normalization_defect.md)
14. [曲线束的爆破解消与纤维类](14_pencil_resolution_and_fiber_classes.md)
15. [四点二次曲线束与奇异纤维](15_four_point_conic_pencils_and_singular_fibers.md)
16. [典范环的乘法与曲面之间的双有理搬运](16_canonical_rings_and_birational_transport.md)
17. [用截面比值算 Kodaira 维数](17_kodaira_dimension_and_computable_models.md)
18. [从交数找出最大的 nef 正部](18_zariski_decomposition_and_maximal_nef_parts.md)
19. [半条固定曲线怎样变成整数消失阶](19_fixed_parts_rounding_and_infinitely_near_linear_series.md)
20. [爆破的 Jacobian 怎样决定局部可积阈值](20_blowup_jacobian_and_log_canonical_threshold.md)
21. [尖点的阈值与乘子理想怎样跳跃](21_cusp_resolution_and_multiplier_ideals.md)
22. [怎样沿 Newton 多边形选择该做的爆破](22_monomial_point_blowups_and_newton_thresholds.md)
23. [为什么乘子理想要检查平移后指数的内部](23_newton_interiors_and_monomial_multiplier_ideals.md)
24. [A 型曲面为什么解开成一串自交负二的曲线](24_du_val_type_a_resolution_and_crepant_forms.md)
25. [曲线穿过奇点时，例外链怎样给出拉回的分母](25_type_a_intersection_lattice_and_divisor_class_group.md)
26. [循环商曲面的格怎样长成一串例外曲线](26_cyclic_surface_quotients_and_hirzebruch_jung_fans.md)
27. [同一条例外链怎样读出典范指数和差数](27_cyclic_surface_discrepancies_and_canonical_index.md)
28. [把典范除子的指数变成一层循环覆盖](28_canonical_cyclic_cover_as_a_du_val_surface.md)
29. [曲线本身虽光滑，商点为何仍留下分数系数](29_quotient_axis_adjunction_and_the_different.md)
30. [平面双有理变换的重数账，为什么前三项会超过次数](30_cremona_base_multiplicities_and_noether_inequality.md)
31. [只看无穷远的一次收缩，能否预测迭代的次数](31_birational_degree_growth_and_henon_stability.md)

32. [扇图的每一条射线怎样记下边界曲线的交数](32_smooth_toric_surface_intersections_and_star_blowups.md)
33. [把格多边形削掉一个角，除子的交数怎样变化](33_toric_divisor_polygons_and_lattice_corner_cuts.md)

34. [把平面爆破六次以后，为什么恰有二十七条负一曲线](34_six_point_blowup_and_twenty_seven_exceptional_curves.md)
35. [二十七条曲线哪些相交，为什么恰能组成四十五组三曲线](35_exceptional_curve_incidence_and_anticanonical_triples.md)

36. [在六点爆破上选一束有理曲线，为什么也恰有二十七种纤维类](36_six_point_conic_fibers_and_twenty_seven_pencils.md)
37. [十六条截面如何记录五根分裂纤维，收缩的选择为何只剩两种直纹曲面](37_conic_bundle_section_codes_and_ruled_contractions.md)

38. [同一张六点爆破曲面，为什么能有七十二种平面直线类](38_seventy_two_plane_markings_and_cremona_reduction.md)
39. [二十七条负一曲线中，六条互不相交的选择为何组成三十六对](39_six_skew_exceptional_curves_and_double_sixes.md)

40. [七点爆破上，为什么除了直线和二次曲线还出现七条三次曲线](40_seven_point_blowup_and_fifty_six_exceptional_curves.md)
41. [五十六条负一曲线配成对以后，为什么正好给出四次曲线的二十八条双切线](41_degree_two_anticanonical_cover_and_geiser_bitangents.md)

42. [八点爆破上的负一曲线为什么可以不解曲线方程就数出二百四十条](42_eight_point_blowup_degree_one_and_240_exceptional_curves.md)
43. [二百四十条负一曲线的交接，怎样转成 E8 根格的反射与夹角](43_degree_one_root_lattice_reflections_and_exceptional_incidence.md)

44. [度一反典范线性系为什么只留下一个基点，再爆破一次怎样得到椭圆曲面](44_degree_one_anticanonical_pencil_and_rational_elliptic_surface.md)
45. [椭圆曲面的截面怎样组成一整个 E8 格，而二百四十条负一曲线只是最短向量](45_rational_elliptic_sections_mordell_weil_e8_lattice.md)

46. [椭圆曲面出现可约纤维时，截面群为何由整个交数格减去纤维分量得到](46_reducible_elliptic_fibers_and_shioda_tate_exact_sequence.md)
47. [截面高度怎样扣除可约纤维修正，Hesse 三次铅笔为何只有九条截面](47_section_height_corrections_and_hesse_pencil_torsion.md)

48. [椭圆曲线的三次式在一个参数值重根，为什么整张曲面解开后会出现一圈有理曲线](48_semistable_weierstrass_models_and_nodal_fiber_resolution.md)
49. [十二份判别式消失预算怎样同时限制椭圆曲面的典范类、拓扑数和截面群秩](49_elliptic_surface_canonical_bundle_and_semistable_rank_bound.md)

50. [半稳定椭圆曲面的 j 映射，为什么也能数出最少需要多少个奇异底点](50_semistable_j_map_ramification_and_belyi_equality.md)
51. [给 Hesse 椭圆铅笔做一次二次底变换，怎样得到六个奇异纤维的 K3 曲面](51_semistable_base_change_hesse_k3_torsion_and_discriminant.md)

52. [在光滑曲面上，截面数的二次增长为什么只由 Zariski 正部的自交决定](52_nef_surface_volume_and_zariski_positive_part.md)
53. [一条除子已有正体积，为什么它的所有倍数仍可能带着固定曲线](53_cubic_blowup_nef_big_nonsemiample_section_ring.md)

54. [为什么 nef big 除子的有限生成性能够排除所有基点](54_nef_big_finite_generation_and_semiample_contraction.md)
55. [同一个十二点爆破交数矩阵，为什么挠线丛决定能否收缩那条椭圆曲线](55_torsion_cubic_blowup_semiample_elliptic_contraction.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第九章先算总拉回与严格变换的交数，再用 [Castelnuovo 判据](09_intersection_pairing_on_blowups.md#95-从一条负一曲线构造光滑收缩)构造光滑收缩，证明光滑复射影曲面间的双有理态射分解及公共点爆破。第十章从两图粘合计算 Hirzebruch 曲面的 Picard 群、典范类与负截面。第十一章用直线族的初等变换和二次锥的两张图，比较负一截面收缩到光滑点与负二截面收缩到奇点。

第十二章用有限参数化、导理想与半群缺口计算曲线的正规化差额。第十三章把局部差额与平面算术亏格连接，并核准单项式射影模型在仿射端和无穷远端的贡献。

第十六、十七章以例外负度和余维一延拓解释典范环的双有理搬运；再用截面比值域定义 Kodaira 维数，通过超曲面与曲线乘积算出四种可能。

第十八章从有限交数约束推出有效曲面除子的 Zariski 分解；第十九章证明任意整数次数上的固定部分取整，并算尽两次无穷近爆破后一个线性系的截面数。

第二十章把第八章的典范除子公式变为积分判据，算出普通多重点的对数典范阈值；第二十一章接第三章尖点模型的方程账，逐项补上 Jacobian 并用积分计算整条乘子理想跳跃序列。

第二十二章用逐点爆破主化平面单项式理想，把阈值化为 Newton 边的法向比值；第二十三章从分子的沿除子阶证明指数平移后的内部判据，并逐项算出乘子理想与跳跃。

第二十四章逐图解消 A 型曲面奇点，用典范二形式证明每条例外曲线自交为负二；第二十五章计算例外交叉链的逆矩阵、分数拉回与局部模型的 Weil 类群之间的关系。

第二十六章将 A 型链推广到经典循环商曲面的 Hirzebruch–Jung 细分；第二十七章从两条边射线读出典范指数、类群与例外差数，并用交数核对。

第二十八章把典范指数实现成显式循环覆盖，并在覆盖上找出 A 型方程；第二十九章沿坐标轴取对数留数，算出商点在伴随公式中留下的分数系数。

第三十二章从光滑扇图的射线关系算边界与典范交数，并把星形细分识别为逐点爆破；第三十三章用格多边形的支撑数、截角和格点读出线性系与亏格怎样改变。

第三十四章从两份交数限制精确分类平面六点爆破的二十七条负一曲线并逐项构造；第三十五章计算完整交接图、四十五个反典范三曲线组及强正则共同邻居数。

第三十六章从 Picard 数值及二次 Cremona 换标实现六点爆破上的二十七个有理纤维铅笔，每个恰有五根分裂纤维；第三十七章用十六条负一截面的偶校验码计算交数，并依五次分量收缩的奇偶确定两种 Hirzebruch 曲面。

第三十八章以整数交数和逐次 Cremona 降阶得到七十二种平面直线拉回类；第三十九章由幺模正交补及唯一伙伴行证明六条不交曲线与标记对应、三十六组双六及其显式配对恒等式。

第四十、四十一章分类七点爆破的五十六条负一曲线，证明反典范丰沛和无基点，构造分支于光滑四次曲线的二重覆盖，并由伙伴对计算二十八条双切线及 Geiser 对合的交数格作用。

第四十二、四十三章以八点位置和亏格不等式证明度一反典范丰沛，再由 Riemann–Roch、互补对合实现二百四十条负一曲线；以 E8 型正定偶幺模正交补、根反射次数下降及传递性完整计算曲线交接。

第四十四章用反典范RR消没与交数一解出唯一简单基点，爆破得到无可约纤维的有理椭圆曲面；第四十五章将截面类固定投影到E8正交格，以Riemann–Roch实现全部向量，并由一般纤维Picard限制证明Mordell–Weil加法和根截面交数。

第四十六、四十七章允许九点铅笔爆破出现可约纤维，以带权交数平方和证明 Shioda–Tate 整数正合列，再由正交投影及链逆矩阵推导高度修正；Hesse 铅笔的四个三角纤维给出精确的九条挠截面。

第四十八章以线丛粘合 Weierstrass 方程，从判别式消失阶及保底坐标的结点变换导出 A 型解消与完整 I_n 纤维循环；第四十九章追踪留数典范标架、相对对偶及 Euler 数，证明射影直线底的 Hodge 数、典范维数和半稳定 Shioda–Tate 秩上界。

第五十、五十一章由归一化j映射的Riemann–Hurwitz分支预算得到半稳定纤维数下界及Belyi取等条件；再通过Hesse铅笔二次底变换构造六纤维K3，由分量同态和截面高度排除新增挠点并算NS判别式。

第五十二、五十三章借助曲面 Riemann–Roch、消失与取整分解建立一般有效除子体积等于 nef 正部平方；再在三次曲线上十二点爆破构造 nef big 非半丰除子，通过限制非挠线丛和 Kodaira 消失求固定阶恰一，并证明截面环非有限生成。

第五十四、五十五章用截面环 Veronese 生成、基理想消解及 nef 体积/Hodge 指标证明有限生成等价半丰；再以十二点爆破的挠性限制、两次 Kodaira 长正合序列及 ample 子系构造收缩，判定同一数值下的周期固定阶及椭圆例外奇异点。
