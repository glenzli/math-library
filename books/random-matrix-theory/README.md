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

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

前面建立 Wigner 半圆律的矩法与确定性秩一外点；第四、五章转向样本协方差的二部闭路、Marchenko–Pastur 整体谱律及零点质量。第六章从 Stieltjes 变换恢复区间质量并量化有限秩变化，第七章在统一第四矩条件下从 Schur 补直接得到固定虚部的半圆变换估计。整体谱与极端特征值、边缘波动仍是不同的问题。

第八章从 GOE 的高斯比较与集中得到极端特征值的半圆谱边；第九章精确计算两个低阶谱迹，证明一般 Lipschitz 谱平均的集中。更细的谱边涨落和一般谱统计的中心极限定理不在这两章的结论内。

第十、十一章改用复 Hermitian 的 GUE，由谱坐标的 Jacobian 求精确有限维密度，再用 Hermite 投影核计算相关、计数和谱方差。
