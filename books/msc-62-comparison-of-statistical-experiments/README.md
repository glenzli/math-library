# 统计试验的比较

同一个未知状态可以用不同装置观测。给了第一台装置的读数，能否只靠抽签重现第二台装置在各状态下的读数分布？若可以，就能照搬第二台装置支持的决策。若只能近似重现，误差又能给决策损失多大的保证？本册从有限的读数表出发，把这两个问题写成可计算的比较准则。

## 正文

1. [第一章　从一种读数能否重现另一种](01_blackwell_comparison.md)。用同一随机核比较两个试验，证明有限 Blackwell 判别的两个方向，并与充分统计量联系。
2. [第二章　重现有误差时会损失多少决策能力](02_total_variation_deficiency.md)。用总变差定义单向缺陷，证明三角不等式和有界损失传递，并计算二元模型中的精确值。

[习题解答](SOLUTIONS.md)

## 先修与接续

第一章使用有限概率、条件概率、有限维欧氏空间的紧性和随机决策的期望损失。第二章使用第一章的核复合。决策方面可先读《统计决策论》的[有限试验、风险与 Bayes 规则](https://github.com/glenzli/math-library/blob/58f990651c769781763c33bc0cd4f902097c3df8/books/msc-62-statistical-decision-theory/01_finite_experiments_and_bayes_rules.md)。试验压缩的具体做法可参照《概率论与数理统计》的[充分统计量](https://github.com/glenzli/math-library/blob/58f990651c769781763c33bc0cd4f902097c3df8/books/probability-and-statistics/11_sufficient_statistics_and_unbiased_estimation.md)，也可对照《信息论》的[有限信道数据处理](https://github.com/glenzli/math-library/blob/58f990651c769781763c33bc0cd4f902097c3df8/books/information-theory/06_data_processing_for_finite_channels.md)。

本册属于 MSC 62B15 统计试验理论。有限比较和缺陷的下一步，是在一般可测空间上处理随机核的存在与误差，再用局部试验描述大样本中可作出的决策。[MSC2020 分类表](https://zbmath.org/static/msc2020.pdf#page=164)

进一步阅读可从 Blackwell 的比较定理与 Torgersen 关于试验比较的专著开始。本册两章的有限结论均在正文中证明。[Blackwell（1953），Equivalent Comparisons of Experiments](https://doi.org/10.1214/aoms/1177729032) · [Torgersen，Comparison of Statistical Experiments](https://www.cambridge.org/core/books/abs/comparison-of-statistical-experiments/preface/96468C12284FF301F64B262B15DF62CE)
