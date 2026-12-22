# 非参数统计

本书从具体例子进入非参数统计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [非参数统计的对象与第一个例子](01_introduction_to_nonparametric_statistics.md)
2. [从局部计数到核密度估计](02_kernel_density_bias_variance.md)
3. [从窗口中的读数估计一条回归曲线](03_kernel_regression.md)
4. [用局部直线修正边界偏差](04_local_linear_regression.md)
5. [观测位置随机时，局部曲线为什么会偏](05_random_design_bias_and_pointwise_inference.md)
6. [选带宽时，别让一个点给自己打分](06_leave_one_out_bandwidth_selection.md)
7. [最近邻回归与随机半径](07_nearest_neighbor_regression.md)
8. [最近邻密度、覆盖概率与边界](08_nearest_neighbor_density_and_coverage.md)
9. [正交级数密度、整体风险和非负投影](09_orthogonal_series_density_and_projection.md)
10. [最小二乘密度选型与独立验证](10_least_squares_density_selection_and_holdout.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三至六章处理从核回归到随机设计和带宽选择；第七、八章令窗口随样本位置自动开合，分别控制最近邻回归的偏差和密度估计中随机体积的误差。

第九章为正交投影密度给出精确整体风险和非负修正，第十章从无偏留一评分走到独立验证的有限样本选择保证。
