# 辛几何

同一个哈密顿系统既能用位置和动量描述，也能沿能量轨道用作用量和角度描述。本书从余切丛、哈密顿流和 Poisson 括号起步，证明辛形式的局部正规形，研究如何用动量函数去掉圆对称，并用生成函数和余切丛描述辛变换及 Lagrange 子流形的邻域。先修为流形的局部坐标、微分形式和常微分方程的局部存在唯一性；第二章明确给出 Cartan 公式和流的用法。

当前版本为扩写中的阶段稿。

## 正文

1. [为什么闭一形式的图像是 Lagrange 子流形](01_introduction_to_symplectic_geometry.md)
2. [哈密顿流为什么保存辛形式](02_hamiltonian_flows_symplectic.md)
3. [两种运动怎样共享同一个守恒量](03_poisson_bracket_conserved.md)
4. [同一条周期轨道能否用一个角度走完整圈](04_action_angle_cylinder_oscillator.md)
5. [余切提升与典范一形式](05_cotangent_lifts_canonical_form.md)
6. [Darboux 坐标与 Moser 方法](06_darboux_and_moser.md)
7. [圆作用的动量与辛约化](07_moment_maps_and_circle_reduction.md)
8. [从一个函数恢复一次辛变换](08_generating_functions_for_symplectic_maps.md)
9. [Lagrange 子流形附近为什么是余切丛](09_lagrangian_neighborhoods_and_deformations.md)

10. [非交换对称的动量：每个方向都可读，还要能一起变换](10_equivariant_moment_maps_and_poisson_brackets.md)
11. [非交换约化：从固定动量到多边形空间](11_nonabelian_reduction_and_polygon_spaces.md)
12. [保辛同位与通量：一条回路扫过的有向面积](12_symplectic_isotopies_and_flux.md)
13. [平坦环面的通量格与哈密顿终点](13_flat_torus_flux_lattice_and_hamiltonian_endpoints.md)
14. [余各向同性约束与特征叶约化](14_coisotropic_constraints_and_characteristic_reduction.md)
15. [余各向同性邻域：把缺失的辛方向补回去](15_coisotropic_neighborhoods_and_gotay_model.md)
16. [正定二次型如何分成一组互不干扰的振子](16_williamson_normal_form_and_quadratic_frequencies.md)
17. [体积不变，还不能把球塞进一根任意细的圆柱](17_linear_symplectic_projection_and_ellipsoid_capacity.md)
18. [从多面体的几条边，拼出一个光滑辛空间](18_delzant_polytopes_by_torus_reduction.md)
19. [沿动量多面体量体积，边长为什么不能用欧氏尺子](19_toric_moment_volume_and_trapezoid_examples.md)
20. [Lagrange 子空间的 Maslov 绕数与穿越型](20_lagrangian_grassmannian_and_maslov_crossing.md)
21. [Dirichlet 共轭点与 Morse 指数](21_dirichlet_conjugate_points_and_morse_index.md)
22. [从周期格得到 Liouville–Arnold 作用角坐标](22_liouville_arnold_action_angle_from_period_lattices.md)
23. [整仿射坐标的转换与环面 monodromy](23_integral_affine_transitions_and_torus_monodromy.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

下一步可把单个圆对称的动量推广到多个或非交换的对称方向，或研究局部生成函数及邻域模型在相交 Lagrange 子流形之间能给出哪些不变量。第七章的约化限定为圆作用的正则自由情形。

对照阅读：Ana Cannas da Silva，[Lectures on Symplectic Geometry](https://link.springer.com/book/10.1007/978-3-540-45330-7) 中的 “Moser Theorems”、“Darboux–Moser–Weinstein Theory” 和 “The Marsden–Weinstein–Meyer Theorem”。

第十章扩展第七章的圆对称，检验动量等变性和 Poisson 括号；第十一章在一般紧李群的正则自由层，以稳定子作约化，并用折叠对角线读出四边形空间的辛面积。

第十二、十三章从扫掠柱面积与闭一形式定义辛通量，进而计算标准环面的通量格，并用平移分解得到哈密顿终点的充要条件。

第十四章辨认余各向同性约束的特征叶及光滑商条件；第十五章构造特征丛对偶上的 Gotay 模型并证明紧情形邻域的辛唯一性。

第十八章由 Delzant 的格法向做环面约化并逐面读取稳定子；第十九章在梯形模型中算出动量推前体积及格边长所给的辛面积。

第二十章用行列式平方定义 Maslov 绕数并从对称酉矩阵证明穿越型计数；第二十一章把 Dirichlet 二次型的负方向跃迁精确识别为共轭点，并同该 Maslov 计数比较。

第二十二章从正则紧纤维的周期格证明 Liouville–Arnold 作用角坐标；第二十三章用整仿射过渡分离周期格的单值障碍与作用一形式的正合性。
