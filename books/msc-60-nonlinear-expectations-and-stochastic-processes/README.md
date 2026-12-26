# 非线性期望与随机过程

若一份观测只有有限种可能结果，但其概率律只知道属于某个允许集合，可以对每个随机变量记录它的最大期望。这个记录一般是次线性的。把它用于两个依次读出的随机变量时，还要指定怎样嵌套读数。顺序因此会进入独立性定义，也决定有限步随机和怎样积累不确定的方差。

本书对应 MSC2020 的 60G65。本册首两章只在有限样本空间和有限步上构造这些对象。预备知识为有限概率、线性代数和欧氏空间中的紧性。第一章用有限维延拓直接证明上期望的表示，第二章描述随机变量的有序联合律。《随机控制》从策略与转移出发处理相关的嵌套问题，可对照其[第二十八章](https://github.com/glenzli/math-library/blob/be7a4444c4a6a83aed3e98e295687dd8ae78b1ad/books/stochastic-control/28_nested_expected_shortfall_and_rectangular_risk.md)与[第三十二章](https://github.com/glenzli/math-library/blob/be7a4444c4a6a83aed3e98e295687dd8ae78b1ad/books/stochastic-control/32_coupled_transition_regimes_and_rectangularity_gap.md)。

## 正文

1. [第一章　哪些概率律能共同给出一个上期望](01_finite_sublinear_expectations.md)
2. [第二章　有序独立怎样累积不确定方差](02_ordered_independence_and_variance.md)

[习题解答](SOLUTIONS.md)与两章各五道练习配对。

## 后续阅读路线

3. 有限树上的条件次线性期望。明确历史、条件测试空间与塔式性质。
4. 有限步鞅与最大不等式。辨别哪些估计只需零均值不确定，哪些还需条件结构。
5. 无限离散时间。讨论一致性与扩张、容量的连续性以及函数空间。
6. 非线性大数与中心极限。引入相应的收敛概念和额外假设，再陈述有限步以外的结果。
7. $G$-正态与 $G$-布朗运动。说明路径空间上的构造和连续时间增量条件。

## 参考阅读

Peng 的专著给出一般次线性期望、非线性分布与有序独立。本书首两章的表示、有限乘积构造及二阶矩公式均在书内证明。[Shige Peng, Nonlinear Expectations and Stochastic Calculus under Uncertainty, Springer](https://doi.org/10.1007/978-3-662-59903-7)
