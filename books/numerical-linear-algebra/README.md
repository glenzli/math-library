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
18. [加一条弹簧后，怎样从旧频谱读出新频谱](18_secular_equations_and_rank_one_eigenvalue_updates.md)
19. [把三对角矩阵切成两半，再把全部振型接回来](19_tridiagonal_divide_conquer_and_eigenbasis_certificates.md)
20. [正矩阵的幂迭代，怎样知道自己已经够接近](20_positive_matrix_perron_lines_and_projective_certificates.md)
21. [矩阵有零元素时，幂迭代会停在循环里吗](21_primitive_power_iteration_cycles_and_lazy_shifts.md)
22. [全最小二乘：最小奇异方向何时给出有限解](22_total_least_squares_projective_attainment_and_shifted_equations.md)
23. [行列缩放、全最小二乘的普通极限与扰动裕量](23_scaled_total_least_squares_and_ordinary_limit.md)
24. [Flexible GMRES、可变右预条件与停步秩](24_flexible_gmres_and_variable_right_preconditioning.md)
25. [非精确 Krylov 乘积与原残差证书](25_inexact_krylov_products_and_certified_residual_gaps.md)
26. [全历史 Anderson 与 GMRES：搜索空间和停滞](26_full_memory_anderson_and_gmres_stagnation.md)
27. [有限历史 Anderson 的正则与真实残差保护](27_regularized_anderson_and_true_residual_safeguards.md)

28. [高斯随机值域与 Frobenius 误差](28_gaussian_randomized_range_and_frobenius_error.md)
29. [随机幂迭代与带/不带谱间隙的误差界](29_randomized_power_iterations_and_gap_bounds.md)

30. [高斯子空间嵌入与压缩最小二乘](30_gaussian_subspace_embeddings_and_sketch_least_squares.md)
31. [随机残差的独立检查与置信界](31_independent_random_residual_estimation_and_confidence.md)

32. [行杠杆分数与 Gram 矩阵谱集中](32_row_leverage_sampling_and_gram_concentration.md)
33. [岭杠杆分数与正则化谱逼近](33_ridge_leverage_and_regularized_spectral_approximation.md)

34. [Nyström 半正定列近似与广义 Schur 补](34_nystrom_psd_approximation_and_schur_complements.md)
35. [主元 Cholesky 与随机残差迹衰减](35_pivoted_cholesky_and_random_trace_decay.md)

36. [最大体积交叉插值与逐元素误差](36_maximum_volume_cross_interpolation.md)
37. [CUR 最优核心与双侧投影误差](37_cur_optimal_core_and_two_sided_projection.md)

38. [从矩阵幂到正交旗标：对称正定矩阵的 QR 迭代](38_symmetric_qr_iteration_and_flag_convergence.md)
39. [移位的多项式滤波和对称三对角矩阵的精确分离](39_shifted_qr_polynomial_filters_and_deflation.md)
40. [没有解完整的线性系统，怎样把逆矩阵读数夹住](40_lanczos_gauss_radau_inverse_quadratic_bounds.md)
41. [同一次 Lanczos 循环，怎样同时给一族矩阵函数读数上下界](41_monotone_stieltjes_matrix_function_quadratic_bounds.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第十章实现无须显式因子的预条件 CG，区分谱团与残差证书；第十一章以对称 Lanczos 给出 Ritz 残差与谱矩求积。后续章节依学科主线安排如下。

1. 浮点误差
2. 特征值迭代
3. 对称不定系统的 Krylov 方法

第十六章通过 Golub–Kahan 双对角化建立 LSQR 的投影与残差证书；第十七章读出 Ritz 过滤多项式，并区分早停、混合正则化和固定子空间扰动界。

第十八章从秩一更新的极点间隙求谱，并区分精确消去与单根证书；第十九章递归合并三对角谱，用残差与正交误差验收整套振型。

第二十四章区分可变右预条件下的搜索方向和残差基，刻画何时幸运停步；第二十五章把非精确乘积和正交误差写进原残差，给出可核实的停止预算。

第二十六章把全历史 Anderson 的混合点与 GMRES 对齐并辨别停滞；第二十七章分清线性拟合量与真实残差，分析有限历史的正则和压缩保护。

第二十八章由奇异坐标重构与高斯伪逆矩建立随机低秩的均方和概率误差界；第二十九章区分谱间隙衰减与无间隙的谱范数幂次根控制，并核对逐步正交化会保留的精确值域。

第三十章由高斯长度尾界和有限网得到整个子空间的嵌入保证，区分压缩最小二乘与随机 QR 预处理；第三十一章用独立探针估计平方残差、谱范数，并为自适应重复检查安排失败预算。

第三十二章用列空间的杠杆分数决定加权抽行，推导精确均方误差和矩阵 Chernoff 估计；第三十三章加入岭正则化尺度，以有效维数、谱逼近和右端项误差区分数据矩阵与正则化解的准确度。

第三十四章用平方根投影证明 Nyström 近似的半正定性、插值与 Schur 补残差，建立低秩正则化预处理证书；第三十五章把主元 Cholesky 写成逐次增加投影方向，并通过随机主元条件期望研究迹尾衰减。

第三十六章将列行插值扩展到一般矩形矩阵，由最大体积子块的余子式控制逐元素误差；第三十七章用 Frobenius 正交投影确定 CUR 最小范数核心与双侧误差分解，控制二次压缩中的残差耦合。

第三十八章将普通对称正定 QR 迭代还原为矩阵幂的正交旗标，证明图坐标谱间隙界；第三十九章从移位多项式得到滤波界，证明对称三对角保持、精确移位后的独立末尾块及近似分离误差。

第四十章以 Lanczos 前块和固定左节点给逆二次型做双边包围；第四十一章将夹逼单调推广到正 Stieltjes 混合和逆平方根读数。
