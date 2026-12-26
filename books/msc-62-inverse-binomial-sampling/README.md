# 固定成功次数的序贯估计

在测试中反复打开一个开关，每次只记录指示灯是否点亮。若希望收集到三次成功，试验做几轮由数据决定，最后一次也确定为成功。即使某次试验恰好得到和固定轮数设计相同的记录，点估计的抽样性质与置信区间的参照事件仍需按各自设计计算。

本册在独立 Bernoulli 模型中推导固定成功次数的无偏估计和精确停止时刻的置信区间。对应 MSC2020 的 62L12。[MSC2020，第 167 页](https://msc2020.org/MSC_2020.pdf#page=167)

## 正文

1. [等到第几个成功，观察了什么](01_stopping_on_success_and_unbiased_estimation.md)。从停时样本空间求等待分布，证明无偏估计的构造、完全性与方差最优性。
2. [用停下来的轮数反解概率区间](02_tail_inversion_at_the_stopping_time.md)。用二项尾和停止时刻尾的等价关系反演区间，并与固定样本量和带上限的设计比较。

[习题解答](SOLUTIONS.md)按两章各五题配对。

## 先修与接续

需要独立 Bernoulli 试验、二项分布和基本的条件期望。一般停时下的置信序列采用另一种同时覆盖保证，可接读库内相应章节。[《概率论与数理统计》标准离散分布](https://github.com/glenzli/math-library/blob/20aaa8be3ad5a9e11f72a83720a3628ab7541ae0/books/probability-and-statistics/03_standard_discrete_distributions.md) · [《统计假设检验》序贯证据与置信序列](https://github.com/glenzli/math-library/blob/20aaa8be3ad5a9e11f72a83720a3628ab7541ae0/books/statistical-hypothesis-testing/14_anytime_evidence_and_confidence_sequences.md)

后续可研究不同损失下的精度度量、达到最大试验次数时的删失似然，以及固定精度与随机成功次数之间的设计选择。逆二项抽样的经典估计及固定宽度问题可参照以下研究。[Mendo，Estimation of a probability with optimum guaranteed confidence in inverse binomial sampling](https://doi.org/10.3150/09-BEJ219)
