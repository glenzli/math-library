# 随机微积分

本书从具体例子进入随机微积分，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [简单被积过程与 Itô 等距](01_introduction_to_stochastic_calculus.md)
2. [为什么平方增量的总和没有消失](02_brownian_quadratic_variation.md)
3. [把阶梯过程逼近到极限还剩下哪些性质](03_ito_integral_l2_completion.md)
4. [两个随机积分之间怎样计算协方差](04_ito_isometry_weighted_covariation.md)
5. [多项式的伊藤公式](05_ito_formula_polynomial.md)
6. [连续的 Itô 积分与二次变差](06_continuous_ito_integral_and_quadratic_variation.md)
7. [连续 Itô 过程的伊藤公式](07_ito_formula_for_continuous_ito_processes.md)
8. [先在安全界内计算：停时、局部积分与局部鞅](08_stopped_integrals_local_martingales.md)
9. [给定同一团噪声，随机微分方程有几个解](09_lipschitz_stochastic_differential_equations.md)
10. [局部解、爆炸与 Lyapunov 界](10_local_sde_and_lyapunov_nonexplosion.md)
11. [有界 Girsanov 换测度](11_bounded_girsanov_change_of_measure.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第八章把确定时域上的 Itô 积分推广到停时局部化，并区分局部鞅与真鞅。第九章用 Picard 迭代构造全局 Lipschitz 的随机微分方程，通过 OU 模型连到离散时间序列。第十章把有界区间内的解拼成最大局部解，再用 Lyapunov 界排除爆炸。第十一章在固定时域内用指数鞅换测度，并验证改写后的噪声仍是布朗运动。后续可研究无界倾斜的真鞅条件，以及随机微分方程与扩散半群的生成元。
