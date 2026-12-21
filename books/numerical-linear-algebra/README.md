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

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

下一批章节依学科主线安排如下。

1. 浮点误差
2. 特征值迭代
3. 对称不定系统的 Krylov 方法
