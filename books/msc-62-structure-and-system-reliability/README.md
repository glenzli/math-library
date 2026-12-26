# 系统结构与可靠性

每个部件的存活概率已经给出时，系统的存活概率还取决于哪些部件可以替代，哪些部件始终必需，以及它们怎样共同失效。本书先用工作与失效的子集描述结构，再把系统寿命表示为可交换部件寿命的次序统计量混合。

本书对应 MSC2020 的 62N05。前两章使用有限集合、独立性、二项分布与次序统计量。可先复习单个寿命的存活事件与排序后的样本。[《生存分析》第 1 章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/survival-analysis/01_introduction_to_survival_analysis.md)、[《经验过程》第 27 章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/empirical-processes/27_uniform_order_statistic_spacings_and_maximum_gap.md)

## 正文

1. [第一章　从部件的开关推到系统的可靠度](01_structure_functions_and_component_reliability.md)
2. [第二章　系统停在第几次部件失效](02_structure_signatures_and_order_statistics.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 模块和多级结构的组合。追踪子系统故障如何影响总系统的结构函数和签名。
4. 相关部件与共同失效。区分交换性、固定时刻的状态分布和并列故障。
5. 部件的重要度。比较固定时刻的可靠度导数与整个使用期内的影响。
6. 寿命观测与可靠度估计。从带删失的部件试验估计系统的存活曲线。
7. 维修、更换与更新。用更新过程描述重复失效，区分一次寿命与长期可用时间。

签名与对角可靠度的 Bernstein 表示见 Marichal 与 Mathonet 的文章第 2 节。第一、二章给出了工作子集计数和可交换寿命混合的完整证明。[Marichal 与 Mathonet（2013）](https://orbilu.uni.lu/handle/10993/1456)
