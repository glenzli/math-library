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
8. [Viterbi 路径与边际决策](08_viterbi_paths_and_marginal_decisions.md)
9. [正转移与滤波的指数遗忘](09_filter_stability_and_projective_contraction.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六、七章用前后向递推做隐状态推断，再用后验期望次数重估参数。第八、九章分别比较整条路径与逐时刻的决策，并说明正转移条件下何时能定量控制初始分布的影响。
