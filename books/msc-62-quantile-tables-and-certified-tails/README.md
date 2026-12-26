# 统计数表与有证分位数

统计数表的一格可以是格点质量、累计概率、上尾概率，也可以是反解得到的临界值。要复算一格，需要知道它的事件方向、精度与舍入规则。本书先为二项分布建立整数尾和，再用有余项的积分反演正态分位数。范围属于 MSC2020 62Q05 统计数表。[MSC2020 分类，第 168 页](https://msc2020.org/MSC_2020.pdf#page=168)

## 先修

读者需要独立试验、二项系数、整数带余除法，以及连续分布的密度和累计概率。第二章用到微积分中的 Taylor 余项、换元和反常积分。表中的数字由章内递推和向外舍入得到。
[标准离散分布](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/03_standard_discrete_distributions.md) · [连续概率密度](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/06_continuous_probability_densities.md)

## 已写正文

1. [数表里的临界格](01_binomial_tails_and_integer_cutoffs.md)。用整数递推计算二项质量和上尾，再区分左分位数、右侧拒绝起点与边界随机化。
2. [把正态分位数夹在两个可复算的数之间](02_normal_quantiles_with_integral_bounds.md)。用有限积分余项和尾界夹住累积概率，以双向比较核验正态分位数的舍入，并估算远尾的相对精度。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　小样本参考分布 | 用 Gamma、Beta 积分产生卡方、Student 和 $F$ 的表值，说明自由度、单侧与双侧概率怎样决定检索参数。 |
| 04　更大的离散数表 | 比较从众数向两侧累加、对称性、精确卷积和有界误差截断，处理双尾定义不同、整数过大或参数给成区间的表格。 |
| 05　排版与复算 | 为每种表约定事件含等号的方式、分位数定义、显示精度和校验区间，用概率、分位数互查以及单调性检查转录和插值。 |

正态参考量怎样进入置信区间，可接读正态位置与预测。离散统计量出现并列时，可接读随机化与精确概率的讨论。
[正态置信区间与预测](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/19_exact_normal_confidence_and_prediction.md) · [精确置换与随机化概率](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/statistical-hypothesis-testing/04_permutation_exact_randomized_p.md)
