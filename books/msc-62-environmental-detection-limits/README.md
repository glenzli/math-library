# 环境浓度的检出限

环境浓度观测可能给出一个数值，也可能只记录“小于检出限”。本书用虚构浓度和已知阈值说明记录律怎样形成，未检出部分的总体均值能辨认到什么范围，以及变量阈值与额外分布模型各提供了什么信息。主题归入 MSC2020 62P12。[MSC2020 分类，第 168 页](https://msc2020.org/MSC_2020.pdf#page=168)

## 先修

第一章使用条件概率、概率密度与原子。第二章用到概率测度上的积分及对数似然微分。这里的阈值是即时读数的报告规则。独立巡检下按事件发生时段记录的区间删失，可参照生存分析教材中的相应章节。
[连续概率密度](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/06_continuous_probability_densities.md) · [一般区间删失的格质量似然](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/survival-analysis/14_grouped_interval_censoring_and_em.md)

## 已写正文

1. [低于检出限的样本留下了什么](01_detection_record_and_censored_likelihood.md)。把标记质量与可见测度写成同一个观测律，推导左删失似然，并区分真实零、低阈值下未检出和支持范围不足时的均值边界。
2. [从不同检出限读出总体均值的边界](02_sharp_mean_bounds_and_truncation.md)。求有界非负模型的尖锐均值集合，解释独立变阈值怎样增加可见范围，再比较对数正态删失与截断的得分。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　从总体界到样本不确定性 | 分别估计标记质量与可见均值，构造有限样本的区间，并区分识别集合宽度与抽样误差。 |
| 04　两种阈值记录与仪器误差 | 将只能定位在一个区间的报告并入似然，研究测量噪声、舍入和潜在浓度各在哪一步进入模型。 |
| 05　随地点或批次变化的检出限 | 用已记录的采样设计和协变量刻画何时阈值条件独立，比较分组总体的识别范围。 |

Helsel 的第 2 版专著可用来接读环境资料中各种报告机制和适用的统计方法。本册的识别界和得分在各自明确的模型下逐项推导，章内数字均为虚构例子。[Helsel，第 2 版，Statistics for Censored Environmental Data Using Minitab and R](https://onlinelibrary.wiley.com/doi/book/10.1002/9781118162729)
