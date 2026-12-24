# 随机矩阵

先处理一个可完全计算的例子，再建立随机矩阵的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [从一张随机矩阵到谱矩](01_random_matrix_theory_foundations.md)
2. [从闭路计数到半圆律](02_wigner_moments_and_semicircle.md)
3. [一个秩一扰动能把谱边推多远](03_rank_one_perturbations_and_outliers.md)
4. [样本协方差的谱矩：在行和列之间来回走](04_sample_covariance_bipartite_moments.md)
5. [Marchenko–Pastur 律：连续谱旁为什么还留着零点的质量](05_marchenko_pastur_law_and_zero_atom.md)
6. [只知道一条复变换曲线，怎样数回区间里的特征值](06_stieltjes_inversion_and_rank_bounds.md)
7. [删掉一行一列，为什么还能读出半圆](07_schur_complements_and_global_semicircle.md)
8. [半圆的边缘：最大特征值真的停在二吗](08_goe_extreme_eigenvalues_and_gaussian_comparison.md)
9. [把全部特征值加起来，波动有多大](09_goe_linear_spectral_statistics.md)
10. [GUE 的谱坐标与 Hermite 归一化](10_gue_eigenvalue_jacobian_and_hermite_norms.md)
11. [Hermite 核、特征值计数与谱方差](11_gue_hermite_kernel_and_spectral_counts.md)
12. [一个窗口里的粒子数，怎样拆成独立的投币](12_spectral_count_bernoulli_decomposition.md)
13. [窗口越来越长，特征值计数为什么只抖动一点](13_circular_kernel_and_logarithmic_counts.md)

14. [GOE 的一个方向，为什么也看见半圆](14_goe_directional_spectral_concentration.md)
15. [顶端特征向量里，还剩多少原来的信号](15_spike_alignment_and_spectral_shrinkage.md)

16. [总体协方差里的尖峰，何时把样本谱顶推开](16_spiked_sample_covariance_outlier.md)
17. [样本协方差的主方向，到底和尖峰有多近](17_spiked_covariance_eigenvector_overlap.md)
18. [矩阵元素各自抖动，为何特征值之间会互相推开](18_hermitian_diffusions_and_dyson_coordinates.md)
19. [特征值能靠得很近，为什么始终不会碰上](19_dyson_noncollision_and_two_eigenvalue_gaps.md)
20. [非 Hermitian 高斯矩阵的谱为何铺成圆盘](20_complex_ginibre_schur_and_circular_law.md)
21. [圆盘边缘还有点，怎么区分溢出和最外一颗](21_ginibre_radial_gamma_and_edge_counts.md)
22. [许多闭路相加，为什么不同次的迹有独立的高斯极限](22_ginibre_trace_wick_cycles_and_joint_gaussians.md)
23. [只读谱点半径，光滑统计量的波动有多大](23_ginibre_smooth_radial_statistics_and_centering.md)
24. [高斯 Gram 矩阵的 Bartlett 分解与行列式矩](24_gaussian_gram_bartlett_factorization_and_determinant_moments.md)
25. [复 Wishart 的 Laguerre 核与最小特征值精确分布](25_complex_wishart_laguerre_kernel_and_smallest_eigenvalue.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

前面建立 Wigner 半圆律的矩法与确定性秩一外点；第四、五章转向样本协方差的二部闭路、Marchenko–Pastur 整体谱律及零点质量。第六章从 Stieltjes 变换恢复区间质量并量化有限秩变化，第七章在统一第四矩条件下从 Schur 补直接得到固定虚部的半圆变换估计。整体谱与极端特征值、边缘波动仍是不同的问题。

第八章从 GOE 的高斯比较与集中得到极端特征值的半圆谱边；第九章精确计算两个低阶谱迹，证明一般 Lipschitz 谱平均的集中。更细的谱边涨落和一般谱统计的中心极限定理不在这两章的结论内。

第十、十一章改用复 Hermitian 的 GUE，由谱坐标的 Jacobian 求精确有限维密度，再用 Hermite 投影核计算相关、计数和谱方差。

第十二章给有限投影的独立 Bernoulli 计数表示和方差发散判据；第十三章用圆上的正交模式严格算出正弦核计数的对数方差及高斯极限。固定窗口、随尺度增长的计数和最大特征值的波动仍须分别讨论。

第十四章用 GOE 正交不变性和球面加权平均验证第三章的确定性外点前提；第十五章补全临界与亚临界方向重叠，把有限阶顶点灵敏度接到单方向 Frobenius 重建。固定参数的极限不等于临界尺度的波动结论。

第十六、十七章转向高斯样本协方差中的总体秩一尖峰：从矩阵乘积换序与 Marchenko–Pastur 变换证明谱顶阈值，再换回样本坐标，定量比较顶端特征向量和总体方向。两个极限均适用于固定正尖峰，不是临界尺度的涨落定理。

第十八章从单特征值扰动微分提取实对称与 Hermitian 矩阵扩散的逆间距漂移，核对噪声归一及联合平稳谱。第十九章用对数 Vandermonde 障碍证明非碰撞，并计算两粒子间距的径向扩散、近零幂次和精确平稳律。

第二十章用酉 Schur 体积和复单项式正交推导 Ginibre 的精确谱密度，并给高斯圆律的样本概率收敛。第二十一章用独立 Gamma 的径向表示求边缘密度、外侧点数的平方根均值与四次根波动，再比较最大半径的两种尺度。

第二十二章用复 Gaussian 配对精确算出迹幂的混合矩，并从循环配对推出联合独立的高斯极限；第二十三章把光滑径向统计化成独立 Gamma 三角阵，确定常数量级的方差与中心修正。
