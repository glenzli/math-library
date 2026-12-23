# Poisson 几何

从可退化的函数括号出发，逐步研究辛叶、约化、模类和余切 Lie 代数丛，再通过群胚乘法构造底空间的 Poisson 结构与线性例子的全局积分。

当前版本为扩写中的阶段稿。

## 正文

1. [退化的三维括号与球面 Casimir](01_introduction_to_poisson_geometry.md)
2. [正则 Poisson 括号怎样分出辛叶](02_regular_poisson_and_symplectic_leaves.md)
3. [Lie–Poisson 括号与余伴随轨道](03_lie_poisson_and_coadjoint_orbits.md)

4. [Weinstein 分裂与横向秩](04_weinstein_splitting_and_transverse_rank.md)
5. [Dirac 括号与约束子流形](05_dirac_brackets_and_constraint_submanifolds.md)
6. [余切 Lie 代数丛与零速度方向](06_cotangent_lie_algebroid_and_isotropy.md)
7. [余等向子流形、基本函数与约化](07_coisotropic_reduction_and_basic_functions.md)
8. [模向量场与 Hamilton 流的不变密度](08_modular_vector_fields_and_invariant_densities.md)
9. [幂次退化圆柱的 Poisson 上同调](09_poisson_cohomology_of_degenerate_cylinders.md)
10. [箭头复合时，辛形式怎样传到底空间](10_symplectic_groupoids_and_base_poisson.md)
11. [Lie 群的余切丛怎样积分线性 Poisson 括号](11_cotangent_groupoids_and_lie_poisson_integration.md)
12. [从一族叶的面积变化读出余切代数丛的曲率](12_leafwise_area_variation_and_cotangent_curvature.md)
13. [球面周期与一个不能积分的正则泊松流形](13_spherical_periods_and_nonintegrable_poisson_example.md)
14. [把一个速度和一张一形式放在一起](14_dirac_graphs_and_leafwise_forms.md)
15. [给叶上的辛形式加一项，什么时候还能取逆](15_poisson_gauge_by_two_forms.md)
16. [Poisson 张量在一层上失去一对方向，怎样写成标准形](16_log_symplectic_form_and_b_darboux_coordinates.md)
17. [奇异层的余留如何记录周期与返回映射](17_log_residue_cohomology_and_cosymplectic_mapping_torus.md)
18. [允许多向量穿过奇异层，为什么不会多出上同调](18_log_poisson_cohomology_and_normal_quotient.md)
19. [奇异圈的位置固定后，曲面上的对数辛形式还剩哪些差别](19_log_symplectic_surface_moser_and_deformations.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第一章用三维三重积看到，Poisson 括号的秩可以变化，Casimir 可以把运动限制在同一水平集。第二章把常秩区的 Hamilton 方向整理成切片，从括号恢复叶上的辛形式，再用带参数的 Moser 方法同时规范化各叶。第三章从 Lie 代数推出线性 Poisson 括号，用余伴随轨道处理一类秩可以变化的例子。第四章在秩变化处通过一对交换的 Hamilton 流逐对拆分辛方向，再读出横向秩和一阶稳定 Lie 代数。第五章用第二类约束构造 Dirac 括号，解释如何给实际横截面配上诱导结构。第六章把函数括号推到余切 Lie 代数丛，用锚的核描述点上的稳定 Lie 代数；第七章从基本函数和正规化子得出余等向约化，再证明辛形式如何在光滑叶空间下传。后续可研究更一般的横向线性化和 Lie 代数丛可积性。

第八章用模向量场检验能否选出所有 Hamilton 流共同保持的正密度。第九章在幂次退化圆柱上完整计算 Poisson 上同调，区分横向 Taylor 系数与圆周的周期障碍。第十章由乘法辛形式恢复底括号和余切 Lie 代数丛，第十一章通过 Lie 群的余切群胚积分线性括号。

## 参考文献

- Eckhard Meinrenken，[Introduction to Poisson Geometry](https://www.math.utoronto.ca/mein/teaching/MAT1341_PoissonGeometry/Poisson8.pdf)（2017 年讲义），§1.4、§3.2 可对照线性 Poisson 结构与辛叶，§8.6 为一般分裂定理的另一种证明，§3.6 可对照第五章的横截子流形。本书沿用第一章 $X_f(g)=\{f,g\}$ 的约定。

- Alan Weinstein，[The local structure of Poisson manifolds](https://doi.org/10.4310/jdg/1214437787)，*Journal of Differential Geometry* 18（1983），第 2、4 节分别讨论分裂与线性近似。

第十二、十三章用叶辛形式的横向导数计算余切代数丛的曲率，再从源纤维主丛与球面跃迁函数证明处处正则的不可积例子。

第十四章用 Dorfman 括号比较 Poisson 图、闭二形式图与常秩叶向数据；第十五章分离二形式变换的可逆性与 Jacobi 条件，并比较全局规范等价与 Poisson 微分同胚。

第十六章以法向换基及相对 Moser 构造证明对数辛标准形；第十七章分离余留上同调，并用余留的周期区分辛返回映射和稠密叶。

第十八章以余留收缩消去普通复形的法向商；第十九章用闭曲面的余留周期、剩余面积和固定奇异集 Moser 流分类。
