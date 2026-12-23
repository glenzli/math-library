# 接触几何

本书从具体例子进入接触几何，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [不能贴成曲面的二维切平面](01_introduction_to_contact_geometry.md)
2. [接触平面中的曲线怎样投影](02_legendrian_curves.md)
3. [Reeb 流怎样给出 Darboux 坐标](03_reeb_flows_and_darboux_coordinates.md)
4. [接触 Hamilton 场与辛化](04_contact_hamiltonians_and_symplectization.md)

5. [Legendrian 邻域与一阶喷流](05_legendrian_neighborhoods_and_one_jets.md)
6. [接触型超曲面与周期 Reeb 轨道](06_contact_type_hypersurfaces_and_periodic_reeb_orbits.md)

7. [Gray 稳定性：移动接触平面而非固定接触形式](07_gray_stability_of_contact_structures.md)
8. [精确的 Reeb 返回映射与接触悬挂](08_exact_reeb_return_maps_and_suspensions.md)

9. [整齐闭合的 Reeb 轨道：圆丛、曲率与平行移动](09_regular_reeb_fibrations_and_holonomy.md)
10. [接触约化：先把对称方向送进接触平面](10_zero_level_contact_reduction.md)
11. [Liouville 领圈、完备化与精确配边](11_liouville_domains_collars_and_exact_cobordisms.md)
12. [精确辛形式的面积与 Lagrange 端点作用量](12_exact_holomorphic_area_and_lagrangian_actions.md)
13. [从平面浸入读出 Legendrian 结的标架](13_legendrian_knot_framings_and_lagrangian_projection.md)
14. [横截结的自链绕：一次推开怎样合并两个整数](14_transverse_knots_and_self_linking.md)
15. [在接触流盒里，哪条曲线把曲面分成两侧](15_convex_surfaces_and_dividing_curves.md)
16. [沿分割线变换特征叶，哪些数据不会动](16_fixed_dividing_curves_and_euler_class.md)
17. [一幅前投影里，交叉与尖点各记了什么账](17_front_crossings_cusps_and_classical_invariants.md)
18. [局部加上一对尖点，哪些结的不变量一定改变](18_explicit_legendrian_stabilization_and_transverse_numbers.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第一、二章从三维平面场、Legendrian 曲线和前投影开读。第三章在一般接触形式上构造 Reeb 场，从横截面整理出 Darboux 坐标；三维用直接的积分构造，更高维只在横截面上调用《辛几何》第六章。第四章用接触 Hamilton 函数恢复保接触平面的速度场，再用辛化把接触流提升成辛 Hamilton 流。第五章用一阶喷流与相对 Moser 方程描述紧 Legendrian 的整个邻域；第六章把接触型能量面上的 Reeb 场写成归一化的辛动力，再比较单位余切球面的测地线和椭球面的周期旋转。第七章给出 Gray 稳定性的横向方程，并用严格拉回的轨道障碍区分平面与形式；第八章证明精确返回、非退化轨道的持续及带返回时间的接触悬挂。

第九章把共同闭合的 Reeb 圆变成主丛，辨认曲率和角度误差；第十章考察落入接触平面的群轨道，并证明先取零层商与先辛化的结果一致。

## 参考文献

- Hansjörg Geiges，[Contact manifolds](https://www.cambridge.org/core/books/abs/an-introduction-to-contact-topology/contact-manifolds/A911837265740897F6D6777D63DB8EBB)，见 *An Introduction to Contact Topology*（Cambridge University Press，2008，第 51–92 页），可并读 Reeb 流、接触微分同胚与 Darboux 定理。
- John B. Etnyre，[Convex Surfaces in Contact Geometry: Class Notes](https://etnyre.math.gatech.edu/preprints/papers/surfaces.pdf)，§2.1，比较接触向量场和 Reeb 场。第四章的辛收缩符号沿用本库《辛几何》第二章，故提升的辛 Hamilton 函数记作负的尺度乘积。

- Hansjörg Geiges，[Contact geometry](https://arxiv.org/abs/math/0307242)，§2.4.2，比较一般各向同性子流形的邻域定理。第五章只处理 Legendrian 的最大维情形，并直接构造余切方向。
- Michael Hutchings，[Lecture notes on embedded contact homology](https://math.berkeley.edu/~hutching/pub/bn-draft.pdf)，§1.6，比较接触型超曲面与椭球 Reeb 流；该文用 `π|z|²/a` 归一化椭球，本书的参数是半径平方。[Extensions of the Weinstein conjecture in three dimensions](https://www.math.umb.edu/~eduardo/MCA2013/slides/Hutchings.pdf#page=9) 第 9 页给出单位余切球面上的测地流例子。

第十一、十二章分别沿 Liouville 边界拼接精确辛形式，以及用原始一形式将全纯条带面积化为两个 Lagrange 端点的作用量差；不预设条带存在。

第十三、十四章用 Lagrange 投影的高度差和有向交叉计算 Legendrian 结的标架，再用正横截推开比较旋转数、Thurston–Bennequin 数与自链绕。

第十五章从横穿接触流构造凸曲面的分割曲线；第十六章在固定乘积模型中实现特征叶变形，并把接触平面束的 Euler 评价化为两区示性数之差。

第十七章从前投影的交叉和尖点直接算出接触链绕与旋转数；第十八章给出可拼接的双尖点稳定化，并区分普通结型、Legendrian 同位和横截自链绕。
