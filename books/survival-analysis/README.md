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

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第七章在迟入和右删失并存时重新定义风险集，区分相对存活与绝对存活；第八章用分类型的逆删失权重估计故障比例和期限平均可用时长，说明正性、方差与截权的关系。

第九章用竞争风险乘积限区分分原因风险与累计发生率，第十章利用跨轮零条件均值和轮内互斥推导联合方差，专门说明删失与单原因误算的影响。
