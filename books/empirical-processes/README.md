# 经验过程

本书从具体例子进入经验过程，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [经验分布的联合波动与布朗桥协方差](01_introduction_to_empirical_processes.md)
2. [一条带子能同时罩住整条分布函数吗](02_uniform_empirical_distribution_bands.md)
3. [为什么整条经验误差曲线也收敛](03_empirical_bridge_functional_limit.md)
4. [把分布函数的波动换算成分位数的波动](04_quantile_linearization.md)
5. [把原样本变成一次新的抽样实验](05_empirical_bootstrap_and_conditional_clt.md)
6. [同样用重抽样，为什么中位数可行而最大值不行](06_bootstrap_quantiles_and_endpoint_failure.md)
7. [一致偏差、随机符号与有界差分](07_symmetrization_and_bounded_differences.md)
8. [VC 维、Sauer 计数与一致估计](08_vc_dimension_and_uniform_deviation.md)
9. [Rademacher 收缩与相对风险](09_rademacher_contraction_and_lipschitz_loss.md)
10. [经验度量的覆盖、熵与链式逼近](10_empirical_metric_entropy_and_chaining.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第三、四章从经验桥走到分位数波动，第五、六章讨论重抽样何时可用。第七、八章转向成组的统计查询，用独立副样本、随机符号和可实现的样本迹给出一致误差界。

第九章把固定样本的评分复杂度传递给 Lipschitz 损失，第十章用经验距离和多尺度覆盖逐层控制符号增量。后续可讨论局部复杂度和更精细的风险速率。
