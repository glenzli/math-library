# 稳健优化

本书从具体例子进入稳健优化，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [全年有效的线性约束如何化为范数约束](01_introduction_to_robust_optimization.md)
2. [支持函数与多面体扰动的线性证书](02_support_functions_and_polyhedral_certificates.md)
3. [预算扰动：最坏情形不是每项都到头](03_budget_uncertainty_and_exact_linearization.md)
4. [先订好的与看清需求后再补的](04_adjustable_recourse_and_information.md)
5. [用割告诉主问题：补不出来，还是补得太贵](05_feasibility_and_value_cuts_for_recourse.md)
6. [多面体上的连续分段仿射补救](06_piecewise_affine_recourse_and_triangulation.md)
7. [情景树、非前视与多阶段递推](07_scenario_trees_and_nonanticipative_recursion.md)
8. [概率可以搬动时，怎样求最坏期望](08_total_variation_ambiguity_and_mass_transfer.md)
9. [分布鲁棒性里的距离，怎样变成一张价目表](09_wasserstein_ambiguity_and_transport_pricing.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四章区分先期决策、观测信息和第二阶段补救，并比较有限场景、单纯形顶点与仿射规则的关系。第五章用对偶区分补救不可行和预算不足。第六、七章处理分段仿射补救和多阶段非前视递推；第八、九章转到分布的变化，分别用总变差搬移与 Wasserstein 距离给最坏期望定价。
