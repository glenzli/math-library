# 统计决策论

一次观测有多少价值，要看观测之后可以采取什么行动，以及每种失误要付出什么代价。从一张二值信号表出发，本册把概率模型、行动和损失接成一个决策问题，再用风险向量比较不同准则下的最优规则。

## 有限试验

1. [第一章　读到信号之后怎样选择行动](01_finite_experiments_and_bayes_rules.md)。用有限随机核描述规则，逐参数计算风险，证明固定先验下可以逐观测最小化后验损失。
2. [第二章　怎样用先验给最坏风险作证](02_minimax_and_least_favorable_priors.md)。从可达风险集的凸性证明有限极小极大定理，求最不利先验，并用支撑条件检验规则是否最优。

[习题解答](SOLUTIONS.md)

## 从哪里读起

第一章需要有限概率、条件概率和期望。第二章还用到有限维闭有界集上的连续函数可以取到最值，以及实函数的单侧导数。凸性论证在正文中展开。概率部分可先读《概率论与数理统计》的[有限概率空间与条件概率](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/01_finite_probability_and_conditioning.md)和[随机变量、期望与方差](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/02_random_variables_and_moments.md)。

现有两章构成 MSC 62C 的有限决策基础。了解固定先验后的行动选择，可以接读具体后验模型。希望固定一类错误的概率上限，再压低另一类错误，可以接读有限 Neyman–Pearson 定理。两个方向分别见《贝叶斯统计》的[后验更新](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/bayesian-statistics/01_introduction_to_bayesian_statistics.md)和《统计假设检验》的[简单假设之间的最有力检验](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/statistical-hypothesis-testing/01_introduction_to_statistical_hypothesis_testing.md)。

后续可沿三条问题继续。先用逐点风险支配研究可容许性、完全类和 Bayes 规则的关系。再比较两个试验能为同一批损失提供何种保证，进入 Blackwell 试验比较及充分性。最后转向可测观测空间和非有限行动空间，在证明最优规则存在时处理可测选择、紧性和损失的可积性。渐近极小极大理论接在这一步之后。
