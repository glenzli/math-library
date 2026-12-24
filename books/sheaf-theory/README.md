# 层论与层上同调

同一个空间上的局部数据可随开集改变。把数据限制到较小的开集、把相容的数据粘回去、检验两个截面是否在一点附近相同，这三种操作从连续函数出发就能做。层论把这些操作放在一起，为后续的全局截面与层上同调提供语言。

## 目录

1. [预层、层与粘合](01_presheaves_and_gluing.md)从函数限制建立预层，从重叠开集上的相等建立层条件。读完可分辨常值预层与局部常值函数层，并用匹配族检验它们。
2. [茎、芽与层空间](02_stalks_and_etale_spaces.md)构造邻域上的芽与茎，证明层态射的茎上同构判据，并实现集合值层与空间上局部同胚的对应。
3. [层化与阿贝尔群层](03_sheafification_and_abelian_sheaves.md)用局部代表构造层化，证明逐茎正合判据。
4. [推前、逆像与开嵌入](04_direct_and_inverse_images.md)建立像函子与伴随，计算边界处的直接像和零延拓。
5. [环层、模层与线丛](05_ringed_spaces_tensor_and_line_bundles.md)构造层张量、内部 Hom 和环化空间上的拉回，用转移函数装配圆周上的实线丛。
6. [全局截面与导出全局截面](06_global_sections_and_derived_sections.md)构造内射分解和长正合列，从圆周的角变量得到一个非零连接类。
7. [松弛层与无环分解](07_acyclic_resolutions.md)证明松弛层无环，构造 Godement 分解并计算实直线开集上的局部常值层。
8. [Čech 复形与比较](08_cech_complexes_and_comparison.md)证明有限无环覆盖上的比较定理，完成圆周两弧覆盖的上同调计算。
9. [导出推前与 Leray 谱序列](09_derived_pushforward_and_leray.md)构造推前的高次层及其茎公式，用 Godement 双复形得到 Leray，并检验有限张覆盖的退化。
10. [仿射模层与射影直线](10_affines_and_projective_line.md)证明仿射模层的无环性，计算射影直线线丛的零次和一次上同调。
11. [Grothendieck 站点](11_grothendieck_sites.md)把覆盖改用筛描述，证明覆盖族判据与两次 plus 的层化。
12. [下降与站点比较](12_descent_and_comparison.md)用连续满射计算可表层的粘合，证明稠密全子范畴上的比较定理。
13. [几何态射与空间值下降](13_geometric_morphisms_and_space_valued_descent.md)证明层化保持有限极限，检验基变换比较，利用线丛的同构数据进入空间值下降。
14. [有限偏序的层与逐点图](14_alexandrov_sheaves_as_diagrams.md)用上闭拓扑识别茎与系数图，构造基本投射与内射。
15. [严格链分解与有限层上同调](15_poset_chain_resolution_and_sheaf_cohomology.md)用链的末点收缩证明投射分解，显式计算非恒定系数。
16. [忠实平坦换底为什么不会遮住正合性的缺口](16_faithful_flatness_and_amitsur_exactness.md)
17. [有了重叠上的同构，原来的模能不能造出来](17_effective_descent_of_modules.md)
18. [换底以后，上同调何时仍是原来的张量](18_flat_base_change_and_principal_fiber_sequence.md)
19. [对两套覆盖分别取差分，怎样得到乘积上同调](19_cech_double_complex_and_kunneth_over_fields.md)
20. [图上的构造层：每条边的两端各有一张映射](20_constructible_graph_sheaves_and_cellular_resolution.md)
21. [绕一圈回来：生成树、单值群与扭曲上同调](21_graph_local_systems_and_monodromy.md)
22. [把线丛留下来：乘法群作用的商栈](22_line_torsors_and_quotient_stack_points.md)
23. [加权射影栈：坐标可以归一，标架却未必唯一](23_weighted_projective_stack_charts_and_stabilizers.md)
24. [沿除子取根：归一覆盖与稳定子](24_root_stacks_along_divisors_and_inertia.md)
25. [根栈上的线丛：稳定子权何时看得见](25_root_stack_picard_and_weight_zero_descent.md)
26. [商栈的直像为什么是取不变量](26_quotient_stack_invariants_and_reynolds_projection.md)
27. [同样是秩 p，为什么 μₚ 与常值循环群的上同调不同](27_diagonalizable_stabilizers_and_modular_classifying_cohomology.md)
28. [射影直线的对角线为何只需要两个线丛](28_projective_line_diagonal_and_two_line_bundle_resolution.md)
29. [两条箭头怎样编码射影直线的相干层](29_kronecker_modules_and_projective_line_derived_equivalence.md)
30. [从射影平面的两个对角方程得到三列分解](30_projective_plane_diagonal_and_beilinson_filtration.md)
31. [射影平面的三组顶点和不能漏掉的二步关系](31_beilinson_quiver_and_projective_plane_derived_equivalence.md)
32. [在一族射影直线上，怎样把两块层重新粘起来](32_relative_diagonal_and_rank_two_projective_bundles.md)
33. [在 Hirzebruch 曲面上，哪个系数迫使一条截线留下](33_hirzebruch_surface_cohomology_and_exceptional_blocks.md)
34. [把平面一点吹起后，哪一份层是新增的](34_point_blowup_pushforward_and_exceptional_sheaf.md)
35. [把点层拉回来，就能补齐例外曲线](35_point_blowup_koszul_pullback_and_semiorthogonal_decomposition.md)
36. [穿孔处延拓一份局部系统，哪一种不多添一个点层](36_punctured_disk_perverse_stalks_and_intermediate_extension.md)
37. [结点的两条分支怎样改变交叉上同调](37_nodal_normalization_intersection_cohomology_and_ramified_pushforward.md)
38. [把绕行矩阵变回规范的对数联络](38_logarithmic_disk_connections_and_canonical_extensions.md)
39. [对数 de Rham 复形的哪一部分是中间延拓](39_logarithmic_de_rham_comparison_and_middle_extension.md)

[习题解答](SOLUTIONS.md)逐题给出计算与论证。用 [阅读清单](book.json) 打开本册，可在题面与解答之间往返。

忠实平坦的仿射覆盖留到第十六、十七章：用 Amitsur 复形恢复原模，并把带余循环的模真正下降。

第十八、十九章保留计算上同调的 Čech 复形来做换底与乘积：先定位非平坦纤维新出现的截面，再由两套覆盖的双复形证明域上的 Künneth 公式。

第二十、二十一章在真实拓扑图上用双端点图表分类构造层，并用闭区间无环分解及生成树消元计算局部系统的扭曲上同调。

第二十二章把忠实平坦模下降用于线丛标架与加权坐标并恢复普通射影空间；第二十三章由 fppf 取根覆盖证明加权射影栈的开图，算出其稳定子和普通坐标所遗失的对称。

第二十四章把取根搬到带截面的线丛，构造除子根栈并辨认无穷小稳定子；第二十五章用分次模证明零权线丛正好能下降，并算出根栈的整 Picard 群。

第二十六章用 Reynolds 平均计算有限仿射商栈的直像、投影公式与下降边界；第二十七章在正特征并排比较对角化稳定子与常值循环群，计算两者分类栈的导出不变量。

第二十八章分解射影直线的对角线，用两条线丛恢复任意相干层；第二十九章把这两个生成对象变成有两条箭头的有限模，并逐步证明导出等价。

第三十章用两个局部方程构造射影平面对角线的 Koszul 分解，并沿投影求三列 Beilinson 过滤；第三十一章从箭头交换关系写出任意有限模的两步投射分解，证明射影平面的导出等价并算出新的二阶扩张。

第三十二章用秩二射影丛相对对角线证明两块半正交分解；第三十三章在 Hirzebruch 曲面上逐项计算线丛上同调、固定分量和四条生成线丛的扩张。

第三十四章在两张仿射图中计算吹起推前与例外对象；第三十五章用点层的 Koszul 拉回和支撑滤过证明射影平面单点吹起的半正交分解。

第三十六章从穿孔圆盘的单值化算出反常层的茎、余茎和中间延拓；第三十七章用它计算结点曲线的交叉上同调，并区分有限分歧推前在不同系数下的分裂。

第三十八章用谱条带与收敛换标架证明圆盘上的规范对数延拓；第三十九章用级数与环路积分证明对数 de Rham 比较，并从留数条件实算中间延拓。

## 阅读入口

开篇需要读者会用开集、子空间、积拓扑和连续映射，并能操作集合的等价关系与商集。进入阿贝尔群层时使用核、余核和正合列，计算上同调时使用上链复形。可沿第六至八章从内射分解读到有限覆盖计算。

| 要核对的结果 | 证明位置 |
| --- | --- |
| 层条件的等化子写法与空覆盖 | [匹配族与等化子](01_presheaves_and_gluing.md#12-匹配族与等化子) |
| 连续函数层与常值预层的两个粘合问题 | [点态粘合](01_presheaves_and_gluing.md#13-点态粘合) · [常值数据与局部常值数据](01_presheaves_and_gluing.md#14-常值数据与局部常值数据) |
| 茎的构造及其滤过余极限性质 | [限制到共同邻域](02_stalks_and_etale_spaces.md#21-限制到共同邻域) |
| 层态射的茎上同构判据 | [在茎上检验态射](02_stalks_and_etale_spaces.md#22-在茎上检验态射) |
| 集合值层与局部同胚的对应 | [把芽组成空间](02_stalks_and_etale_spaces.md#23-把芽组成空间) · [从空间取回截面](02_stalks_and_etale_spaces.md#24-从空间取回截面) |
| 内射分解、无环分解与长正合列 | [内射层](06_global_sections_and_derived_sections.md#61-足够多的内射层) · [长正合列](06_global_sections_and_derived_sections.md#63-长正合列) · [无环分解](07_acyclic_resolutions.md#72-godement-分解与无环计算) |
| 有限无环覆盖的 Čech 比较与圆周计算 | [比较定理](08_cech_complexes_and_comparison.md#83-比较到导出全局截面) · [两个开弧](08_cech_complexes_and_comparison.md#84-两个开弧的计算) |
| Leray、仿射无环性与射影直线 | [Leray](09_derived_pushforward_and_leray.md#92-两种过滤的总复形) · [仿射无环性](10_affines_and_projective_line.md#104-仿射无环性) · [线丛计算](10_affines_and_projective_line.md#105-用两张仿射图计算线丛) |
| 站点层化、比较与空间值下降 | [两次 plus](11_grothendieck_sites.md#113-沿覆盖细化做层化) · [比较定理](12_descent_and_comparison.md#123-稠密全子范畴上的比较) · [空间值下降](13_geometric_morphisms_and_space_valued_descent.md#134-空间值截面的下降条件) |

过渡到一般站点时，覆盖由指定的态射族或覆盖筛给出，匹配条件仍在重叠上比较限制。 [《范畴论》第十四章](https://github.com/glenzli/math-library/blob/0decbf8/books/category-theory/14_sites_sheaves_and_topoi.md) · [《凝聚数学讲义》卷一第一章](https://github.com/glenzli/math-library/blob/0decbf8/books/condensed-mathematics/volume-1/01_sites_and_sheaves.md)
