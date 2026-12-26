# 名单实验的统计推断

问卷可以请参与者只报告同意了几项。给一组人原来的条目，再给另一组人多加一项，便可以比较两组的总数，估计有多少人对新增项回答“是”。本册用合成问卷推导这种估计所需的假设、抽签方差和可识别范围。

## 正文

1. [第一章　多加一项以后，两组平均计数相差多少](01_randomization_and_prevalence.md)。从完全随机分配出发，推导比例估计、精确的设计方差及其无偏估计。
2. [第二章　两组计数分布能相差多少](02_cdf_compatibility_and_identification.md)。用两条累计分布的不等式刻画模型兼容性，反演联合比例，并在允许名单引起响应变化时给出尖锐界限。

[习题解答](SOLUTIONS.md)

## 先修与接续

读者需要有限总体、条件概率和离散分布函数。完全随机分配和一般响应的方差公式可参阅[《试验设计》第六章](https://github.com/glenzli/math-library/blob/34c981199c5e2b1d61c77145bc79075a89a2524a/books/design-of-experiments/06_heterogeneous_effects_and_neyman_variance.md)，从固定总体推导抽样性质的方法可参阅[《抽样调查》第一章](https://github.com/glenzli/math-library/blob/34c981199c5e2b1d61c77145bc79075a89a2524a/books/survey-sampling/01_introduction_to_survey_sampling.md)。

本册是 MSC 62P25 社会科学统计应用的一个入口。后续可以研究随机分层、名单条件的统计检验，以及无应答下的敏感性分析。[MSC2020 分类表](https://files.sciengine.com/gridfs/1628689295520825344/MSC2020-MathematicalReviewsandzbMATH.pdf#page=113) · [Blair 与 Imai（2012），Statistical Analysis of List Experiments](https://imai.fas.harvard.edu/research/files/listP.pdf)
