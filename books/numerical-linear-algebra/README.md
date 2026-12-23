# 数值线性代数

先处理一个可完全计算的例子，再建立数值线性代数的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [最小二乘中的正交化与条件数](01_numerical_linear_algebra_foundations.md)
2. [Householder 反射与 QR](02_householder_reflections.md)
3. [连续几次反射怎样把最小二乘变成回代](03_householder_qr_least_squares.md)
4. [用 Givens 旋转追加一行数据](04_givens_incremental_least_squares.md)
5. [带权最小二乘与行缩放](05_weighted_least_squares_scaling.md)
6. [共轭梯度法与 Krylov 子空间](06_conjugate_gradients_and_krylov_spaces.md)
7. [对称特征值的惯性计数与二分](07_symmetric_eigenvalues_and_sturm_bisection.md)
8. [带列主元的 QR 与秩亏最小二乘](08_pivoted_qr_and_rank_deficient_least_squares.md)
9. [Arnoldi 正交化与 GMRES](09_arnoldi_and_gmres.md)
10. [给共轭梯度换尺度，而不丢掉对称性](10_preconditioned_cg_and_spectral_clusters.md)
11. [三项递推怎样给出可校验的近似特征值](11_lanczos_ritz_and_spectral_quadrature.md)
12. [矩阵对称但不定，还能逐步减小残差吗](12_minres_for_symmetric_indefinite_and_singular_systems.md)
13. [正负两团谱，怎样一起控制 MINRES 的收敛](13_minres_spectral_gaps_and_absolute_value_preconditioning.md)
14. [用一整块向量迭代：子空间误差和 Ritz 值误差差一阶](14_block_subspace_iteration_and_quadratic_ritz_error.md)
15. [残差很小，它到底靠近哪一块谱](15_residual_gap_subspace_certificates_and_perturbation.md)
16. [Golub–Kahan 双对角化与 LSQR](16_golub_kahan_bidiagonalization_and_lsqr.md)
17. [LSQR 谱滤波与混合正则化](17_lsqr_filter_polynomials_and_hybrid_regularization.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第十章实现无须显式因子的预条件 CG，区分谱团与残差证书；第十一章以对称 Lanczos 给出 Ritz 残差与谱矩求积。后续章节依学科主线安排如下。

1. 浮点误差
2. 特征值迭代
3. 对称不定系统的 Krylov 方法

第十六章通过 Golub–Kahan 双对角化建立 LSQR 的投影与残差证书；第十七章读出 Ritz 过滤多项式，并区分早停、混合正则化和固定子空间扰动界。
