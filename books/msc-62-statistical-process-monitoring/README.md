# 统计过程监测与控制图

同一种测量按批次重复做，偶尔出现一个偏大的读数。可以规定单次出现多大的异常就报警，也可以记住连续几次偏大的程度。两类规则在基准模型下会多久误报一次，发生变化后又通常要等多久，都可以先在可逐步复算的概率模型里回答。

先修是[二项概率与几何等待](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/03_standard_discrete_distributions.md)、条件概率和[有限马尔可夫链](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/stochastic-processes/01_stochastic_processes_foundations.md)。正文例子是人为指定的概率模型，便于用整数或有理数复算报警行为。用实测数据时，监测模型的批次组成、测量误差和独立性需要另行确认。

## 正文

1. [逐批报警的概率与运行长度](01_batch_alarms_and_run_length.md)
2. [累积和控制图的有限状态计算](02_finite_cusum_and_run_length.md)

[习题解答](SOLUTIONS.md)

## 阅读路线

首两章从单批概率与整体运行长度的联系进入有限状态控制图。沿这条路线可继续学习连续读数的均值图、指数加权移动平均、用历史样本估计基准分布时的误报标定、变化发生在未知时刻的条件延迟，以及多个指标同时监测时的误报分配。模型诊断和准则的选择随统计结构一起展开。本册为 MSC 62P30 的工业统计与控制图分支提供该路线的教材入口。
