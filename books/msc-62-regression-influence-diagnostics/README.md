# 线性回归的影响诊断

拟合一条直线以后，一条记录的残差可能很大，但拿走这条记录，直线未必会明显移动。本册从固定设计的普通最小二乘出发，计算删点对拟合造成的改变，再在正态模型下推导固定行残差的精确检验。

## 正文

1. [第一章　删掉一条记录，拟合会移动多少](01_case_deletion_and_cook_distance.md)。用正交投影解释杠杆，推导秩一删除、留一残差、平方和与 Cook 距离。
2. [第二章　怎样用删点后的尺度衡量残差](02_studentized_residuals_and_fixed_row_tests.md)。分解正态残差中的独立分量，证明内部与外部学生化的差别，并处理看过数据后挑选待检行的问题。

[习题解答](SOLUTIONS.md)

## 先修与接续

第一章使用正定矩阵、列空间和正交投影，第二章再用独立正态变量及 Student 分布。可先复习《概率论与数理统计》的[正态置信区间与预测](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/probability-and-statistics/19_exact_normal_confidence_and_prediction.md)。

已有的局部平滑器删除公式用于带宽选择，也可和回归诊断的全局投影比较。若要限制远处观测对估计的作用，则可接读稳健回归的赋权方式。[《非参数统计》定理 6.2](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/nonparametric-statistics/06_leave_one_out_bandwidth_selection.md#L41) · [《稳健统计》第九章](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/robust-statistics/09_robust_regression_high_leverage.md)

本册属于 MSC 62J20 的线性回归诊断。后续可由单点删除进入成组删除、异方差下的残差校准和广义线性模型的影响诊断。[MSC2020 分类表](https://files.sciengine.com/gridfs/1628689295520825344/MSC2020-MathematicalReviewsandzbMATH.pdf#page=112) · [Cook（1977），Detection of Influential Observation in Linear Regression](https://doi.org/10.1080/00401706.1977.10489493)
