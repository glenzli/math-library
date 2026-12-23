# 等变拓扑

本书从具体例子进入等变拓扑，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [球面上的两种对合留下哪些固定点](01_introduction_to_equivariant_topology.md)
2. [数固定点可以算出多少轨道](02_burnside_fixed_points.md)
3. [同一张图上哪里保留了更多对称](03_orbit_stabilizer_strata.md)
4. [自由作用、覆盖与链转移](04_free_actions_coverings_and_transfer.md)
5. [类空间与 Borel 同伦商](05_classifying_spaces_and_borel_quotients.md)

6. [有限群的上同调平均与轨道商](06_averaging_and_finite_group_equivariant_cohomology.md)
7. [带权圆作用与两点之间的同余](07_circle_actions_and_two_fixed_points.md)
8. [在多个固定点上插值，不一定能拼成一个类](08_projective_torus_actions_and_integral_interpolation.md)
9. [在固定点立方体上，什么时候一条边不够](09_cube_restrictions_and_equivariant_integration.md)

10. [Borel 局部化：逐个看非固定轨道为何消失](10_borel_localization_for_torus_cells.md)
11. [固定集积分：为什么每一项要除以 Euler 类](11_thom_gysin_fixed_point_integration.md)
12. [模二系数下，固定点能比原空间多出多少同调](12_smith_inequality_for_simplicial_involutions.md)
13. [让一次类可逆以后，模二 Borel 上同调只看固定点](13_mod_two_localization_and_antipodal_obstruction.md)
14. [奇素数阶循环群：一次类之外还需要一个二次类](14_odd_cyclic_classifying_spaces_and_bockstein.md)
15. [加权球面上，一整圈的取值何时必须重合](15_weighted_lens_spaces_and_cyclic_orbit_coincidence.md)
16. [什么时候每个普通上同调类都能添上对称性](16_equivariant_formality_and_borel_filtration.md)
17. [扫过哈密顿高度时，固定分支上的类会不会被杀掉](17_hamiltonian_circle_morse_bott_and_euler.md)
18. [完全旗的等变上同调：把一次择线反复做下去](18_complete_flags_borel_and_tangent_weights.md)
19. [完全旗的整系数边同余与反对称积分](19_flag_edge_interpolation_and_alternant_integration.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第五章构造类空间与 Borel 同伦商。第六章在群阶可逆时用覆盖转移算出不变上同调，再用模二反射说明系数条件为何不可忽略。第七章从圆群类空间和有限稳定子出发，算出带权射影直线的固定点同余与局部化。第八章用射影环面作用的 Newton 插值检验整数限制值，第九章用立方差分处理多球面作用并核对固定点积分。第十章从有限环面胞腔证明固定集局部化，第十一章用 Thom 自交公式解释固定分支积分的 Euler 分母。后续可进入 Borel 纤维列的谱序列。

## 补充参考

- Allen Hatcher，[Algebraic Topology，第三章 §3.G](https://pi.math.cornell.edu/~hatcher/AT/ATchapters.html)，可比较有限覆盖的转移、不变上同调与系数条件。
- William Fulton、Dave Anderson，[Equivariant Cohomology in Algebraic Geometry](https://people.math.osu.edu/anderson.2804/eilenberg/)，第一、二、四讲可对照圆群类空间、Borel 上同调与固定点限制。注意左、右作用的约定对关联线丛权重符号的影响。
- Allen Hatcher，[Vector Bundles and K-Theory](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf)，§3.2 说明如何由圆盘丛与球面丛的长正合列推出 Gysin 序列。

第十四、十五章改从张量幂圆束计算奇素数阶循环群的整系数与模素数上同调，利用 Bockstein 规范生成元，再把球丛 Euler 类化成加权球面的整轨道取值重合阈值。

第十六章用 Borel 谱序列证明等变形式性及固定集总 Betti 数判据；第十七章从矩映射的 Morse–Bott 临界层与 Euler 单射证明有理等变上同调的自由性、固定集限制及普通 Poincaré 公式。

第十八章用迭代复射影丛建立完全旗的整 Borel 呈示并计算固定旗的切权重。第十九章从换位曲线和字典序插值证明整系数边同余，接着用反对称和计算旗流形积分并核对降为单圆群后的失效例。
