# 逻辑回归的分离与偏差修正

拟合二元响应时，若一条直线恰好把所有成功与失败分开，增大斜率会让预测越来越接近观察值。对数似然一路上升，却可能找不到有限的最高点。本册给出识别这类数据的有限判据，并推导在分离时仍能得到有限估计的 Firth 方法。

## 正文

1. [第一章　什么时候逻辑回归没有有限的最大似然估计](01_separation_and_finite_mle.md)。比较完全分离、准完全分离与有有限解的数据，证明满秩设计下的充要条件。
2. [第二章　用信息行列式得到有限估计](02_firth_penalty_and_adjusted_score.md)。证明惩罚目标在有限处取到最大值，推导调整得分、半次计数和非凹反例。

[习题解答](SOLUTIONS.md)

## 先修与接续

读者需要伯努利模型、矩阵秩、正定性和多元微分。似然、得分和信息可以从[《概率论与数理统计》第十二章](https://github.com/glenzli/math-library/blob/fe4e5ff4866d03bacbcb7680db1eba3b1a9b16ca/books/probability-and-statistics/12_likelihood_fisher_information_and_estimation.md)复习。第二章会用到 Cauchy–Binet 公式和矩阵迹。

本册属于 MSC 62J12 的广义线性模型。后续可在此基础上研究带权二项模型、惩罚似然的区间推断和多项响应分离。[MSC2020 分类表](https://files.sciengine.com/gridfs/1628689295520825344/MSC2020-MathematicalReviewsandzbMATH.pdf#page=112) · [Albert 与 Anderson（1984），逻辑回归极大似然估计的存在性](https://doi.org/10.1093/biomet/71.1.1) · [Firth（1993），极大似然的偏差修正](https://doi.org/10.1093/biomet/80.1.27) · [Kosmidis 与 Firth（2021），Jeffreys 惩罚与估计的有限性](https://doi.org/10.1093/biomet/asaa052)
