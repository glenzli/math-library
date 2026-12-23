# 验证数值计算

本书从具体例子进入验证数值计算，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [由残差和收缩系数认证线性解](01_introduction_to_verified_numerics.md)
2. [怎样用区间和导数确认根真的在里面](02_interval_root_enclosure.md)
3. [为什么残差很小也可能离解很远](03_condition_number_vs_residual.md)
4. [用 Krawczyk 盒围住非线性方程组的根](04_krawczyk_boxes_for_nonlinear_systems.md)
5. [把定积分围在可核对的区间里](05_certified_quadrature_and_refinement.md)
6. [用近似轨迹和方程缺陷围住初值解](06_picard_tubes_and_defect_bounds.md)
7. [特征对残差、谱隔离与误差界](07_symmetric_eigenpair_residual_bounds.md)
8. [Sturm 计数与认证二分](08_sturm_counts_and_certified_bisection.md)
9. [几根方向贴得太近，怎样验证整个谱团](09_cluster_subspace_residual_certificates.md)
10. [当内积也变了，怎样给广义特征值点数](10_definite_pencils_and_inertia_certificates.md)

11. [逐分量线性围界：一行放大，整个系统仍可收缩](11_componentwise_linear_enclosures_and_weighted_bounds.md)
12. [非精确迭代修正：误差如何积累，最后怎样验收](12_inexact_refinement_and_fresh_residual_certificates.md)
13. [矩阵指数算出来之后，怎样给每次平方留误差预算](13_certified_exponential_and_scaling_squaring.md)
14. [一个能量矩阵，怎样认证所有时刻的衰减](14_lyapunov_residuals_and_uniform_decay_certificates.md)
15. [Bernstein 凸包围栏与细分二阶收紧](15_bernstein_convex_hull_and_subdivision_bounds.md)
16. [开区间 Descartes 变号与有理实根隔离](16_bernstein_descartes_and_rational_root_isolation.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七、八章转到实对称矩阵的特征值：先用残差和隔离区间界住误差，再对三对角矩阵用严格计数和二分证明区间里到底有哪几个特征值。

第九章改为认证整个谱团的子空间与 Ritz 谱；第十章在先验证质量矩阵正定后，利用移位惯性认证广义特征值数目。

第十一章用加权坐标和逐分量传播围住线性解；第十二章分开估计每次修正的运算误差与最后一次可独立核对的残差。
