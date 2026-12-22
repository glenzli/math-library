# 潜变量统计

本书从具体例子进入潜变量统计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [两个已知来源的混合比例怎样估计](01_introduction_to_latent_variable_models.md)
2. [两类潜在群体何时可以从三个观测恢复](02_mixture_identifiability.md)
3. [看不见分组会少掉多少参数信息](03_mixture_observed_information.md)
4. [有限潜标签的 EM：下界、支撑与固定点](04_finite_latent_em_and_likelihood_bounds.md)
5. [正态混合：方差塌缩与有下界的 EM](05_gaussian_mixture_variance_floor.md)
6. [隐马尔可夫链的前向、后向与平滑](06_hidden_markov_forward_backward.md)
7. [Baum–Welch：用后验次数重估隐马尔可夫链](07_baum_welch_expected_counts_and_em.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章用前后向递推、过滤与平滑处理相邻潜状态相关的序列；第七章以期望次数推导 Baum–Welch 更新、似然单调性和不可识别例。后续可研究最可能整条路径、连续观测与识别条件。
