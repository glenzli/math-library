# 随机效应与方差分量

从每个批次量两个零件，六个读数可能来自三个截然不同的生产状态。组内的散布反映同一批次里的误差，批次均值的散布还包含批次本身的变化。把两个尺度分开后，才能判断重复量同一批次与增加新批次各能提高多少精度。

本册从平衡单向高斯随机截距模型出发，推导独立的方差分解、组内相关的精确推断，以及受限最大似然在零方差边界上的计算。对应 MSC2020 的 62J05 与 62J10。[MSC2020，第 166 页](https://msc2020.org/MSC_2020.pdf#page=166)

## 正文

1. [组内读数与批次均值各保留哪种波动](01_gaussian_random_intercepts_and_mean_squares.md)。建立两类均方、组内相关和平均值精度。
2. [怎样检验额外波动并处理零方差边界](02_exact_icc_and_restricted_likelihood.md)。用均方比得到精确检验和置信集，再由误差对比推导受限最大似然。

[习题解答](SOLUTIONS.md)收录每章五道题的完整解答。

## 先修与接续

读者需要正交投影、独立正态坐标、卡方和 $F$ 分布。已有的正态推断教材介绍最基本的枢轴量，裂区设计教材展示由随机化层次导出的另一种误差分解。[正态置信区间与预测](https://github.com/glenzli/math-library/blob/34c981199c5e2b1d61c77145bc79075a89a2524a/books/probability-and-statistics/19_exact_normal_confidence_and_prediction.md) · [裂区设计的两种误差均方](https://github.com/glenzli/math-library/blob/34c981199c5e2b1d61c77145bc79075a89a2524a/books/design-of-experiments/17_split_plot_anova_two_error_strata.md)

接续可研究不平衡重复时的协方差特征值、随机截距的预测与收缩、随机截距和斜率同时变化，以及多个交叉因子的方差分量。单向随机因素的经典实验与方差分析表可参见 NIST 手册。[Variance Components](https://www.itl.nist.gov/div898/handbook/prc/section4/prc44.htm)
