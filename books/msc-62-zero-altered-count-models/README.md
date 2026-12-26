# 零调整计数模型

记录到零次事件，可能来自计数过程本身，也可能来自必为零的状态。本书从零截断 Poisson 出发，建立 Poisson 门槛模型与零膨胀 Poisson 模型，证明完整计数怎样确定参数，并对有限样本给出精确的极大似然边界。这里的常参数模型为计数回归提供分布基础，关联 MSC2020 62J12。[MSC2020 分类，第 166 页](https://msc2020.org/MSC_2020.pdf#page=166)

## 先修

读者需要离散条件概率、Poisson 质量函数、独立样本的似然，以及指数和对数的初等微分。若需要理解潜在来源，先从两个已知来源的有限混合读起。前三个链接固定到本库同一已提交版本。

[标准离散分布](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/03_standard_discrete_distributions.md) · [抽样与参数估计](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/05_sampling_and_estimators.md) · [有限混合的潜标签](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/latent-variable-models/01_introduction_to_latent_variable_models.md)

## 已写正文

1. [零次数由哪些过程产生](01_zero_truncation_and_identification.md)。用相邻正格识别速率，说明门槛模型与 ZIP 何时表示同一计数分布，并处理零速率和恒零的边界。
2. [样本里的零怎样决定拟合](02_likelihood_and_boundary_fits.md)。分解似然并求全局最优，准确处理全零、无零和正计数只有一种值的样本。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　协变量与暴露时间 | 从常参数的逐轮似然出发，引入两个状态的链接函数、Poisson 速率的对数链接和已知暴露偏置项，检查设计条件与参数能否分辨。 |
| 04　零膨胀的边界推断 | 从普通 Poisson 位于 ZIP 族边界出发，研究有限样本下如何比较两族及正则渐近推断的适用条件。 |
| 05　正计数分散度与记录机制 | 比较截断负二项的正计数形状，计算仅保留零指示或记录上限时所能识别的量。 |

门槛型计数模型和 ZIP 回归可追溯至以下论文。现有两章证明所用的识别、最大化和边界结论，并注明常参数假设。[Mullahy，1986，Journal of Econometrics 33，341–365](https://doi.org/10.1016/0304-4076(86)90002-3) · [Lambert，1992，Technometrics 34，1–14](https://doi.org/10.1080/00401706.1992.10485228)
