# 生存分析

本书从具体例子进入生存分析，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [右删失下的风险集与乘积极限](01_introduction_to_survival_analysis.md)
2. [风险集如何累加成累计风险](02_nelson_aalen.md)
3. [两种事件竞争时哪一个先发生](03_competing_risk_incidence.md)
4. [改变一个风险率会怎样改变另一种结果的发生率](04_competing_risk_discrete_intervention.md)
5. [两组的故障次数怎样公平比较](05_logrank_test.md)
6. [不指定基准风险怎样估计风险比](06_cox_partial_likelihood.md)
7. [迟到的设备不该进入早期风险集](07_delayed_entry_and_left_truncation.md)
8. [难以被完整看到的故障，怎样补回分量](08_inverse_censoring_weights_and_restricted_means.md)
9. [只跟踪到一半，也能估计各类故障发生了多少](09_competing_risk_product_limit.md)
10. [同一风险集分给不同出口，误差也会彼此牵连](10_competing_risk_joint_covariance.md)
11. [追踪途中变化的读数怎样改写删失权重](11_sequential_right_censoring_weights.md)
12. [预测与保留权重怎样共同修正失访](12_augmented_survival_weights_and_double_robustness.md)
13. [每台设备只检查一次，如何拼出故障时间分布](13_current_status_isotonic_likelihood.md)
14. [只知道故障发生在哪一段，概率质量应该放在哪里](14_grouped_interval_censoring_and_em.md)
15. [风险比的拟合值为什么会一直长上去](15_cox_likelihood_existence_and_separation.md)
16. [同一天坏了几台设备，还能只比较风险集吗](16_cox_ties_and_conditional_subset_likelihood.md)

17. [状态还能转回来，怎样把多轮的观测接成转移表](17_multistate_product_integrals_and_covariance.md)
18. [同在一间检修室，为什么还要按来路分别算](18_nonmarkov_occupancy_and_landmark_transitions.md)
19. [已经因别的原因离队，为什么还留在分母里](19_subdistribution_hazards_and_cif.md)
20. [竞争事件已经看见，为什么后来还要打折计数](20_censoring_weights_for_subdistribution_risk.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七章在迟入和右删失并存时重新定义风险集，区分相对存活与绝对存活；第八章用分类型的逆删失权重估计故障比例和期限平均可用时长，说明正性、方差与截权的关系。

第九章用竞争风险乘积限区分分原因风险与累计发生率，第十章利用跨轮零条件均值和轮内互斥推导联合方差，专门说明删失与单原因误算的影响。第十一章把逆删失权重推广到随访中更新的历史，第十二章给出增广读数、分阶段的双重稳健偏差公式与样本拆分的条件分析。

第十三章将现状检查写成有序伯努利似然，证明相邻比例合并的极大性；第十四章对一般区间删失分配格质量，并用导数条件找出迭代引入的边界问题。

第十五章以风险集差向量的凸几何区分 Cox 部分似然的无信息方向和分离方向；第十六章用离散赔率给并列故障建立精确条件子集似然，并把它与粗分箱和常用并列近似分开。

第十七章把网格上的多状态转移与风险集、矩阵乘积和联合方差接起来；第十八章区分非马尔可夫路径的总体占用率与指定时点、指定状态组的转移，说明有历史依赖的删失何时可以通过逆保留权重修正。

第十九章区分分原因风险、子分布风险与累积发生率，说明 Fine–Gray 比例模型的解释及相容限制。第二十章分解保留竞争事件的两类逆删失权重，证明固定网格乘积的一致性，推导已知删失规律下的影响量。
