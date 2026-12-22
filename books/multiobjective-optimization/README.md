# 多目标优化

本书从具体例子进入多目标优化，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [加权和能找到哪些 Pareto 点](01_introduction_to_multiobjective_optimization.md)
2. [限制一个目标怎样找回加权和看不到的解](02_pareto_epsilon_constraints.md)
3. [怎样用有限个点展示一条可行前沿](03_dominance_front_epsilon_net.md)
4. [凸上像与弱有效点的支撑](04_convex_upper_images_and_supports.md)
5. [有界交换率与严格正权重](05_proper_efficiency_and_positive_weights.md)
6. [非凸前沿上的 Chebyshev 标量化](06_chebyshev_scalarization_and_ties.md)
7. [参考点剖面与近似前沿的证书](07_reference_level_profiles_and_stability.md)
8. [在哪段前沿上值得多算一个点](08_adaptive_epsilon_front_certification.md)
9. [支配超体积能衡量什么](09_dominated_hypervolume_and_stability.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第四、五章用支撑面解释加权和能选中谁；第六章改用逐项上限盒，在非凸前沿上找回被遗漏的点。第七章把参考点移动、有限候选切换和代表集误差放到同一个剖面里。读过这两章，可以继续研究怎样自适应地加密代表点，以及如何消化求解器给出的上下界。

第八章按门槛区间的宽度和纵向落差自适应取点；第九章计算支配盒的超体积，并给出加性覆盖所能保证的体积精度。
