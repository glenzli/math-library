# 多重网格方法

本书从具体例子进入多重网格方法，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [差分 Jacobi 迭代为何先消去高频误差](01_introduction_to_multigrid_methods.md)
2. [为什么还要把误差拿到粗网格上处理](02_two_grid_error.md)
3. [粗网格为什么能从能量里消掉一个正交分量](03_galerkin_semidefinite_projector.md)
4. [粗解也用迭代：V 循环和 W 循环](04_recursive_v_w_cycles_and_energy.md)
5. [网格越细，V 循环仍然快吗](05_uniform_v_cycle_for_1d_poisson.md)
6. [哪一段边更硬，延拓就该少在那一段改变](06_harmonic_interpolation_and_variable_conductances.md)
7. [粗格跟着边权变，收缩常数能否不变](07_contrast_independent_multigrid_on_chains.md)
8. [拿掉一批网格点后，原来不相邻的点怎样连起来](08_harmonic_elimination_on_grounded_graphs.md)
9. [粗矩阵省掉一些边，怎样知道收敛不会变慢太多](09_schur_preconditioning_and_coarse_edge_certificates.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章通过一维边权的串联关系得到调和粗化，第七章证明匹配边权时两网格与 V 循环的能量界不依赖正边权对比，并用直线插值构造对照。

第八章把调和消去从一维链推广到一般接地图；第九章用能量比较验证粗矩阵删边、块近似与延拓误差。
