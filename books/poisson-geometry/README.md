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

[习题解答](SOLUTIONS.md)

## 继续阅读

第一章用三维三重积看到，Poisson 括号的秩可以变化，Casimir 可以把运动限制在同一水平集。第二章把常秩区的 Hamilton 方向整理成切片，从括号恢复叶上的辛形式，再用带参数的 Moser 方法同时规范化各叶。第三章从 Lie 代数推出线性 Poisson 括号，用余伴随轨道处理一类秩可以变化的例子。第四章在秩变化处通过一对交换的 Hamilton 流逐对拆分辛方向，再读出横向秩和一阶稳定 Lie 代数。第五章用第二类约束构造 Dirac 括号，解释如何给实际横截面配上诱导结构。第六章把函数括号推到余切 Lie 代数丛，用锚的核描述点上的稳定 Lie 代数；第七章从基本函数和正规化子得出余等向约化，再证明辛形式如何在光滑叶空间下传。后续可研究更一般的横向线性化和 Lie 代数丛可积性。

第八章用模向量场检验能否选出所有 Hamilton 流共同保持的正密度。第九章在幂次退化圆柱上完整计算 Poisson 上同调，区分横向 Taylor 系数与圆周的周期障碍。第十章由乘法辛形式恢复底括号和余切 Lie 代数丛，第十一章通过 Lie 群的余切群胚积分线性括号。

## 参考文献

- Eckhard Meinrenken，[Introduction to Poisson Geometry](https://www.math.utoronto.ca/mein/teaching/MAT1341_PoissonGeometry/Poisson8.pdf)（2017 年讲义），§1.4、§3.2 可对照线性 Poisson 结构与辛叶，§8.6 为一般分裂定理的另一种证明，§3.6 可对照第五章的横截子流形。本书沿用第一章 $X_f(g)=\{f,g\}$ 的约定。

- Alan Weinstein，[The local structure of Poisson manifolds](https://doi.org/10.4310/jdg/1214437787)，*Journal of Differential Geometry* 18（1983），第 2、4 节分别讨论分裂与线性近似。
