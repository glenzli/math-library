# 逼近论

从离散采样后的函数表示入手，需要极限、连续性、基本多项式与有限概率。

当前版本为扩写中的阶段稿。

## 正文

1. [Bernstein 多项式与一致逼近](01_bernstein_polynomials_and_uniform_approximation.md)
2. [最佳多项式逼近的存在性](02_best_polynomial_approximation.md)
3. [Chebyshev 多项式的首一极值问题](03_chebyshev_extremal_monic_polynomials.md)
4. [Stone–Weierstrass 定理](04_stone_weierstrass_theorem.md)
5. [Jackson 定理与逼近速度](05_jackson_modulus_and_polynomial_rates.md)
6. [等距交错与唯一的最佳多项式](06_chebyshev_alternation_and_uniqueness.md)
7. [为什么多项式在端点附近能转得更快](07_bernstein_and_markov_derivative_bounds.md)
8. [逼近得快，究竟说明哪一种光滑](08_inverse_approximation_in_cosine_metric.md)
9. [曲线穿过每个数据点，误差为什么还会放大](09_lagrange_barycentric_interpolation_and_stability.md)
10. [把点布在端部附近，能少放大多少误差](10_chebyshev_nodes_and_equispaced_growth.md)
11. [给 Taylor 逼近加一个分母，哪些条件还要重新检查](11_pade_taylor_contact_and_defects.md)
12. [高斯求积怎样同时给 Padé 找到正确的分母](12_positive_measures_gauss_pade_and_errors.md)
13. [最佳有理逼近到底要交错几次](13_rational_minimax_alternation_and_defects.md)
14. [采样点上拟合通过，怎样证明确实没漏掉整个区间](14_certified_rational_fits_and_bernstein_positivity.md)
15. [只准用指定的幂，遗漏的一项最少差多远](15_sparse_power_spaces_and_exact_gram_distances.md)
16. [先逼近导数，再收回整条曲线的一致误差](16_muntz_uniform_density_and_integrated_approximants.md)
17. [VP 滤波的均匀稳定性和近最佳多项式](17_vallee_poussin_filters_and_near_best_polynomials.md)
18. [过采样的滤波 Chebyshev 重建、噪声与混叠](18_oversampled_filtered_chebyshev_reconstruction.md)
19. [基数 B 样条及其居中格点矩](19_cardinal_b_splines_and_centered_lattice_moments.md)
20. [正权样条取样与三次准插值](20_positive_spline_sampling_and_cubic_quasi_interpolation.md)

- [近年研究导读](FRONTIER.md)
- [研究资料与来源](SOURCES.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与数学分析的一致收敛、数值分析的插值、Fourier 调和分析并读。

第七章证明内部与端点的 Bernstein、Markov 导数尺度，第八章回到第五章的 Jackson 核，说明怎样在余弦角度上把逼近速度倒推为正则性。第九章用重心式和 Lebesgue 常数量出节点误差，第十章对比 Chebyshev 根节点和等距节点的增长。后续可继续学习正交多项式、样条和局部逼近、函数空间的逼近性质。

第十五章用 Cauchy–Gram 公式算稀疏幂的精确平方距离及全平方可积密度判据；第十六章用积分提升到一致误差，证明正指数趋于无穷时的经典 Müntz–Szász 定理。

第十九章用卷积和格点矩构造居中的基数样条；第二十章比较正权采样与局部曲率修正，得到三次重现、四阶误差和噪声界。
