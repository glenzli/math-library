# 分布无关的容忍区间

用两个样本值形成区间时，可以问它以多大概率包含给定比例的总体。取样前决定秩与样本量，能够精确回答这个问题。本书从固定两端之间的概率间距出发，推导总内容与左右尾同时达标的概率，说明有原子时闭区间保留怎样的保证。本路线属于 MSC2020 62G15。[MSC2020 分类，第 165 页](https://msc2020.org/MSC_2020.pdf#page=165)

## 先修

需要条件概率、分布函数和二项分布。第一章直接引用经验过程教材中均匀次序统计量的间距定理及合并间距的 Beta 分布。预测评估教材把单端校准阈值用于共形分数，可用来进一步比较总体内容和预测覆盖。

[《经验过程》第 27 章，均匀间距和合并间距](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/empirical-processes/27_uniform_order_statistic_spacings_and_maximum_gap.md) · [《概率预测评估》第 50 章，校准分数的容忍水平](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probabilistic-forecast-evaluation/50_conformalized_quantile_intervals_and_calibration_tolerance.md)

## 已写正文

1. [样本两端之间包含多少总体](01_population_content_between_fixed_ranks.md)。建立双端区间的总体内容，算出 Beta 分布、二项保证和平均预测覆盖，比较事前与事后选择。
2. [按尾部要求决定样本量](02_sample_size_tail_budgets_and_atoms.md)。反解最小样本量，用三项计数控制两个方向的遗漏，并证明任意分布下闭区间的共同下界。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　多组候选端点与同时保证 | 对候选区间的排名或内容作联合计算，处理观察样本以后再选择端点。 |
| 04　离散总体与额外随机化 | 分析当端点都是跳跃位置时保证如何变化，比较封闭区间和随机化概率刻度的用途。 |
| 05　多维样本怎样定义容忍区域 | 从固定双端到预先给定的多维候选区域，学习用样本量和区域复杂度控制覆盖。 |

历史教材以不同分布的次序统计量讲解非参数容忍区间，并从平均覆盖过渡到内容保证。当前两章给出固定规则的精确计算和有原子时的直接耦合证明。[NBS《Measurement Evaluation》，非参数容忍区间](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nbsspecialpublication700-2.pdf#page=26)
