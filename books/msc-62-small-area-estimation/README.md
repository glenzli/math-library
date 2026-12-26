# 小域估计与 Fay–Herriot 模型

同一次抽样调查可以覆盖很多地区，但各地样本量可能相差很大。给样本少的地区单独算一个均值，往往比给样本多的地区算出的均值更容易波动。本册把每个地区的直接估计与各地共有的回归结构合在一起，从已知方差的最佳线性无偏预测走到平衡情形的经验预测。

本册对应抽样调查的 MSC2020 62D05，讨论地区层级模型。[MSC2020，第 164 页](https://msc2020.org/MSC_2020.pdf#page=164)

## 正文

1. [怎样把直接估计和共同回归合在一起](01_area_model_and_linear_unbiased_prediction.md)。给出地区层级模型、最优收缩权重、广义最小二乘预测及其精确误差。
2. [怎样从地区间变动估计收缩强度](02_balanced_variance_estimation_and_empirical_prediction.md)。用残差平方和估计地区随机效应方差，计算边界点概率，并比较经验预测和已知方差预测。

[习题解答](SOLUTIONS.md)收录两章各五道题的完整解答。

## 先修与接续

需要随机变量的均值和协方差、正交投影、线性回归及卡方分布。这里的预测误差在地区模型和抽样误差的联合分布下计算。[《抽样调查》第 13 章的设计型回归估计](https://github.com/glenzli/math-library/blob/b68e07f49015e9a3f692c5b9b83d4dfe9f2881ad/books/survey-sampling/13_chi_square_calibration_and_greg.md)

一般地区的抽样方差不必相等。进一步可研究异方差下的方差分量估计、置信区间及调查估计的不确定性。[Statistics Canada，《Estimation of small area means》](https://www150.statcan.gc.ca/n1/pub/12-001-x/2015001/article/14161/02-eng.htm)
