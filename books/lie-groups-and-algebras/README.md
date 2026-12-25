# 李群与李代数

从矩阵乘法、交换子和指数进入李群，比较同态的微分与全局性质，再计算三维旋转群的双覆盖。需要线性代数、群与同态、单变量微积分。第二章引入流形的局部坐标，第三章用有限维逆函数定理从相对闭性构造矩阵子群的坐标。第八章开始用到流形上的积分及有限维表示，第十章用到 Hilbert 空间和紧自伴算子。

当前版本为扩写中的阶段稿。

## 正文

1. [李括号与矩阵李代数](01_lie_brackets_and_matrix_algebras.md)
2. [矩阵李群与单位元处的切向量](02_matrix_lie_groups_and_tangent.md)
3. [矩阵指数与单参数子群](03_exponential_and_one_parameter_groups.md)
4. [矩阵李群的伴随作用与交换子](04_adjoint_action_and_matrix_commutators.md)
5. [左不变向量场与李括号](05_left_invariant_vector_fields.md)
6. [李群同态、覆盖与齐性空间](06_lie_group_homomorphisms_and_kernels.md)
7. [从单位四元数到三维旋转的双覆盖](07_su2_so3_and_the_double_cover.md)
8. [Haar 密度、右平移与模特征](08_haar_densities_and_the_modular_character.md)
9. [紧李群平均与 Schur 正交](09_compact_group_averaging_and_schur_orthogonality.md)
10. [紧群上的矩阵系数为什么足够多](10_peter_weyl_and_compact_convolution.md)
11. [SU(2) 的类积分与不可约特征标](11_su2_class_integration_and_characters.md)
12. [酉群的谱坐标与 Weyl 积分](12_unitary_spectral_coordinates_and_weyl_integration.md)
13. [交替 Fourier 基与酉群迹矩](13_alternants_and_unitary_trace_moments.md)
14. [两组二元多项式如何合成：Clebsch–Gordan 分解](14_clebsch_gordan_through_binary_polynomials.md)
15. [在球面上看见三维旋转的全部不可约表示](15_spherical_harmonics_and_the_rotation_representation.md)
16. [从交替行列式认出酉群的不可约表示](16_unitary_irreducible_characters_and_weyl_dimension.md)
17. [一行谱指数怎样变成一张交错权表](17_unitary_branching_and_gelfand_tsetlin_weights.md)
18. [张量幂的双中心化：酉群和位置置换](18_schur_weyl_tensor_power_commutants.md)
19. [酉矩阵元的 Haar 平均：从置换 Gram 矩阵读出矩](19_haar_unitary_entry_moments_by_permutation_gram.md)
20. [酉群的热为何不能只给每个特征角做独立扩散](20_unitary_radial_laplacian_and_weyl_denominator.md)
21. [特征标怎样把酉群的类热核写成一个行列式](21_unitary_class_heat_kernel_and_fermionic_determinant.md)
22. [奇维旋转的固定轴，怎样改写特征角的密度](22_odd_special_orthogonal_weyl_density.md)
23. [偶维没有固定轴，为何同一组特征值会有两种定向](23_even_special_orthogonal_weyl_orientation_and_pfaffian.md)
24. [紧辛群的共轭配对与正弦行列式](24_compact_symplectic_spectral_coordinates_and_weyl_density.md)
25. [正弦投影怎样精确数出紧辛群的迹波动](25_symplectic_sine_projection_and_exact_trace_covariances.md)
26. [李代数同态怎样积分为李群同态](26_integrating_lie_algebra_homomorphisms.md)
27. [最大环面怎样给紧群的共轭类作坐标](27_maximal_tori_and_weyl_integration.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

可先读第一至七章，建立矩阵李群、李代数和群同态的联系。沿这条基础路线继续，可读[第二十六章](26_integrating_lie_algebra_homomorphisms.md)，看李代数同态怎样积分到单连通群、又怎样沿覆盖下降，再回第八章学习紧群积分。

核对一个矩阵子群是否有自然的流形结构时，可查阅[第三章的矩阵闭子群定理](03_exponential_and_one_parameter_groups.md#37-闭性怎样产生子群坐标)。从群作用找球面等齐性空间的坐标，或构造闭正规子群的商李群时，可查阅[第六章的陪集坐标和局部截面](06_lie_group_homomorphisms_and_kernels.md#65-用横切片给陪集作坐标)。基础的括号计算可与《微分几何》并读，半单李代数的根、权与模可接读《李代数表示论》。

第八章从单位元的密度描述左、右 Haar 密度，给出伴随行列式的换元规则；第九章用紧群平均构造不变内积、Schur 正交与同型分量投影。第十章以紧卷积算子证明 Peter–Weyl 完备性，第十一章由三维球面的 Haar 权重算出 SU(2) 的全部不可约特征标与经双覆盖下降到 SO(3) 的条件。

读过 Haar 密度与双侧平均后，可按[第二十七章](27_maximal_tori_and_weyl_integration.md)建立最大环面共轭、Weyl 群和一般类积分。第十二章与第二十二至二十四章分别在酉群、正交群和紧辛群中把这个 Jacobian 算成显式角度因子。

第十四章在双齐次多项式里构造 Clebsch–Gordan 分量；第十五章用调和分解把三维旋转群的不可约表示落实到球面函数上。

第十六章把交替商的整性、正交范数及单位元极限合起来，证明酉群不可约特征标分类；第十七章用列相减推出逐层限制的交错规则，并给出 Gelfand–Tsetlin 表的环面权。

第二十二、二十三章逐张旋转平面计算奇、偶维特殊正交群的 Weyl 密度，并用 Pfaffian 看清偶维中同谱但不同的定向共轭类。
