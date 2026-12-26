# 评分一致性的数学

两列评分有多少项相同，既取决于两列怎样配对，也取决于各类别在每列出现多少次。本册用自造的有限表分析这两个因素。先算固定二元边际时一致率和 Cohen κ 的全部可达值，再对有序评分比较顺序耦合，最后求固定边际随机排列下的精确矩和尾概率。

## 阅读顺序

1. [相同的一致率可以有不同的 κ](01_binary_kappa_and_margins.md)。从四格表推导 Fréchet 区间、κ 的格点范围及退化情形。
2. [有序评分相差一档还是两档](02_quadratic_kappa_and_order.md)。用平方差定义二次加权 κ，并以协方差和排序证明固定边际下的上下界。
3. [保留两边的计数，随机重配会怎样](03_fixed_margin_permutations.md)。从超几何交叠和有序序列的排列协方差求精确均值、方差与离散尾概率。

[习题解答](SOLUTIONS.md)与各章题目逐题配对。阅读只需有限概率、组合计数与方差。书中各列评分及表格均为合成例。

## 既有入口与来源

- 《代数统计》第一章定理 1.1 与 §1.3 已给出一般列联表固定边际的条件律与二元超几何入口。本册第三章用同一计数律求特定的一致性系数的分布。
- Cohen 的两篇论文分别给出名义尺度一致性系数以及带权版本。本册的固定边际界、排列矩及例题在书内推导。[A Coefficient of Agreement for Nominal Scales](https://doi.org/10.1177/001316446002000104) · [Weighted Kappa](https://pubmed.ncbi.nlm.nih.gov/19673146/)

本册对应数学测评方面的 97D60。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=220)

[CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)
