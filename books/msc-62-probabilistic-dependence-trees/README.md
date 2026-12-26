# 概率依赖树

一张完整的离散联合表需要记录所有变量的组合。依赖树只保留一棵树上的二维边际，再用条件概率把它们接成一个联合分布。本书给出固定树的最优性证明，也说明怎样用互信息选择树、怎样直接从频数表拟合以及哪些多变量关系会被舍掉。

本书对应 MSC2020 的 62H22。前两章使用有限概率、条件分布、相对熵和互信息，树的选择规则在书内证明。各例的概率表与记录均为人工构造。[《信息论》第 2 章　互信息](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/information-theory/02_mutual_information.md)、[《信息论》第 4 章　相对熵与经验偏差](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/information-theory/04_relative_entropy_and_empirical_deviations.md)

## 正文

1. [第一章　沿着给定的树保留两两分布](01_fixed_tree_projection_and_support.md)
2. [第二章　互信息怎样决定该留下哪些边](02_mutual_information_spanning_trees_and_likelihood.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 叶子消去与条件推断。计算有观察证据时的边际和最可能配置。
4. 经验边权的误差。以树间分数差衡量样本量与选边不确定性。
5. 正则化的条件行与缺失数据。考察频数小或观测不全时的拟合目标。
6. 含隐变量的树模型。区分可观测边际、隐状态表示和可辨识性。
7. 从树到带环图。比较分离条件、相容边际与高阶交互。

把离散分布的树近似写成互信息最大权生成树的原文见 Chow 与 Liu。固定树的支撑、极端条件行和边交换在这两章中逐步证明。[Chow 与 Liu（1968）](https://research.ibm.com/publications/approximating-discrete-probability-distributions-with-dependence-trees)
