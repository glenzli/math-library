# 统计图形与有限样本校准

同一分布的两批样本，画成分位数图时也会有不同的弯曲。本册从这些可以由抽样解释的波动出发，先求 Q–Q 图各点的参照范围，再用模拟回答整张图越界有多罕见。

## 正文

1. [第一章　分位数图上的点应当落在哪里](01_order_statistics_and_qq_plots.md)。由完全指定分布的概率刻度得到次序统计量的 Beta 法则，构造观测轴上的逐点参照区间，并处理离散质量的随机化。
2. [第二章　给整张图画一个同时参照带](02_exchangeable_simulation_envelopes.md)。对同一抽样程序下可交换的图形校准全图偏离，再把有限模拟的秩检验写成图带跨界规则。

[习题解答](SOLUTIONS.md)

## 先修与接续

第一章使用分布函数、独立样本和二项计数。第二章使用有限向量、排序和第一章的逐点参照范围。需要时可先读《概率论与数理统计》的[标准离散分布](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/03_standard_discrete_distributions.md)和[连续概率分布](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/06_continuous_probability_densities.md)。

随机化 PIT 另用于评估概率预报。如何根据同一批数据估计参数，也会改变经验过程的极限波动。这两条路线分别见《概率预报评估》的[随机化 PIT](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probabilistic-forecast-evaluation/03_crps_and_randomized_pit.md)及[拟合后的 PIT](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probabilistic-forecast-evaluation/28_fitted_pit_and_projected_empirical_bridge.md)。

本册属于 MSC 62A09 统计图形方法。由有限网格上的图带可继续研究基于秩的曲线排序、空间统计中的多尺度诊断、未知参数下的精确重采样与经验过程的连续指标置信带。[MSC2020 分类表](https://zbmath.org/static/msc2020.pdf#page=164)
