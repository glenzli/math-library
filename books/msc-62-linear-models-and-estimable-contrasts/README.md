# 线性模型与可估对比

固定设计线性模型将每条观测的均值写成未知系数的线性组合。即使同一均值有多组系数表示，仍可用列空间做拟合，用零空间判断哪些对比可估，再为这些对比建立有限样本推断。全书用重复测量、两组比较和缺失组合的析因表来检验这些推导。所属分类为 MSC 62J，范围聚焦固定设计的经典线性模型。

## 先修

读者需要矩阵的列空间、零空间、秩和正交投影，以及期望、协方差、独立性和正态密度。第一章只用有限二阶矩。第二章从标准正态密度在正交变换下的换元证明所需投影结论，再由独立平方和定义 $t$ 和 $F$ 分布。
[正交投影与最小二乘](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/optimization-and-variational-methods/02_projections_and_least_squares.md) · [随机变量与矩](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/02_random_variables_and_moments.md) · [连续密度](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/06_continuous_probability_densities.md)

## 已写正文

1. [系数有几种写法，哪些量仍由观测决定](01_fixed_design_and_estimable_contrasts.md)。由观测等价类导出可估性，再用正交分解证明任意秩设计下的 Gauss–Markov 定理。
2. [从剩余的方向读出误差](02_gaussian_projection_and_exact_inference.md)。从高斯正交分块推出残差自由度、单对比的 $t$ 区间，以及多个可估限制的精确 $F$ 检验。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　消去干扰变量 | 对背景变量先取残差，再拟合目标项。由投影恒等式证明部分回归公式，并说明非平衡设计中不同可估主效应各自在比较什么。 |
| 04　从拟合到预测和诊断 | 判断新设计行的均值何时可估，分别为该均值和独立新读数建区间。用杠杆值与删一拟合解释单点影响，用重复测量区分纯误差和均值失拟。 |
| 05　误差精度不同 | 对已知的正定协方差形状作白化，推导广义最小二乘、加权最小二乘和相应的精确高斯推断。 |
| 06　同时报告多个差值 | 在共同残差估计下构造对比的联合置信域，推导同时覆盖界，并说明检验前固定对比与看完数据再选对比各用什么校准。 |

## 专题衔接

试验设计用同样的可估性问题衡量采样位置如何影响方差。已有章节通过 Elfving 几何选择单一对比的设计，也通过区组共现图解释哪些处理可比较。概率与统计教材中的两样本正态枢轴可与本书第二章的二组例并读。
[单对比最优设计](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/design-of-experiments/20_c_optimal_design_and_elfving_geometry.md) · [不完全区组及其有效电阻](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/design-of-experiments/30_incomplete_block_information_and_effective_resistance.md) · [两样本正态枢轴与 Welch 方法](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/20_two_sample_normal_pivots_and_welch.md)

异常值或远离主体设计的点会改变拟合的可靠性，可接读稳健回归。均值曲线的形状未知时，可用局部线性回归估计曲线及边界行为。若要把均值差解释为干预效应，须引入指派机制或因果识别假设。正则化回归在残差平方和上加入惩罚，以估计偏差换取对不稳定方向的控制；它采用的评价准则超出了第一章对线性无偏估计量的方差比较。
[稳健回归中的高杠杆点](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/robust-statistics/09_robust_regression_high_leverage.md) · [局部线性回归](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/nonparametric-statistics/04_local_linear_regression.md) · [因果推断的数学基础](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/causal-inference-mathematics/01_causal_inference_mathematics_foundations.md)
