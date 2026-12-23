# 单调算子与分裂方法

本书从具体例子进入单调算子与分裂方法，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [旋转型单调场中的外梯度校正](01_introduction_to_monotone_operator_methods.md)
2. [单调方程怎样改写成一次隐式更新](02_proximal_point_resolvents.md)
3. [近端一步究竟减少了多少凸目标](03_proximal_descent_convex.md)
4. [极大单调与 Minty 满射定理](04_minty_surjectivity.md)
5. [前向一步，后向一步](05_forward_backward_splitting.md)
6. [两个预解算子怎样合成一次分裂](06_douglas_rachford_splitting.md)
7. [子空间夹角决定分裂收敛速度](07_subspace_angles_and_relaxation.md)
8. [怎样把一个尖点磨平而不移动最小点](08_moreau_envelope_and_yosida_gradient.md)
9. [走完近端一步，剩下的那一段去了哪里](09_moreau_duality_and_polar_projections.md)

10. [显式映射会把点转开，如何加一次校正](10_forward_backward_forward_monotone_lipschitz.md)
11. [两个近端更新，为什么可以合成一次隐式步](11_preconditioned_primal_dual_splitting.md)
12. [反复修正可能来回摆，怎样收敛到离起点最近的解](12_halpern_anchors_and_strong_fixed_point_selection.md)
13. [近端更新只算到近似值，哪一项还能当成解的证书](13_anchored_resolvent_certificates_and_inexact_steps.md)
14. [多项损失共享一个决定：在乘积空间并行做近端步](14_product_space_consensus_and_parallel_proximal_steps.md)
15. [从一个点到最近的公共可行点：半空间的 Dykstra 修正](15_dykstra_halfspaces_dual_coordinate_projection.md)
16. [反射预解的严格收缩与最优步长](16_reflected_resolvent_contractions_and_optimal_steps.md)
17. [收缩反射分裂与后验残差证书](17_contracting_reflection_splittings_and_residual_certificates.md)
18. [Fitzpatrick 凸表示与单调算子扩大](18_fitzpatrick_functions_and_monotone_enlargements.md)
19. [扩大证书的输运与相对误差近端步](19_enlargement_transport_and_relative_error_proximal_steps.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第二章把 Minty 满射用作经典输入，第四章给出完整证明并用它处理投影。第五章将显式梯度步和隐式预解步合在一起，证明固定步长下的收敛。第六章从两个预解构造 Douglas–Rachford 分裂，第七章计算子空间问题的精确收敛因子。第八章证明近端最低总价的光滑性，第九章算出共轭函数的互补近端点及极锥投影。

第十章将 Lipschitz 单调项的显式修正与弱收敛接起来；第十一章把原始对偶近端分裂写成一次度量预解步，并估计平均鞍点差。

第十二章用锚定权重选择离参考点最近的固定点；第十三章区分近端证书、误差累积与可行性。

第十六章区分一般强单调与光滑梯度的反射收缩界，并求各自的最优步长；第十七章给出两次反射的松弛范围、后验误差和近似迭代界。

第十八章用 Fitzpatrick 函数读出偏离单调图的误差额度；第十九章输运近似图证书，推导相对误差近端步。
