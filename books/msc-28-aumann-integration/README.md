# 可测选择与 Aumann 积分

若一次观测给出的是一个容许值集合，取期望之前还需要从每个集合中选出一个可测的值。所有选择的积分给出另一个集合。其在某个方向上的最远可达值可由逐点最优选择读出，而它是否凸、是否闭，则取决于已经给出的集合以及测度空间允许怎样分配质量。

## 正文

1. [逐点的最优选择何时可测](01_compact_valued_measurable_maximizers.md)。从开集命中可测性导出闭集限制和支撑函数可测性，再构造实现方向最大值的可测选择。
2. [积分后所有可能的值组成什么集合](02_aumann_integrals_and_support_functions.md)。证明 Aumann 积分的支撑公式、凸紧值下的紧凸性，并比较原子与区间上相同有限值集的积分。

[习题解答](SOLUTIONS.md)包含闭集命中、变量方向、两原子积分和积分可积界的例子。

## 先修与出处

需要有限维 Euclidean 空间、可测函数及有限测度上的积分。闭值可测选择定理用于从可测的极大点映射取出一个选择，准确版本见第一章。本书系《描述集合论》第十三章给出相应的闭值选择证明。Aumann 积分源于 Aumann, *Integrals of set-valued functions*, *Journal of Mathematical Analysis and Applications* 12 (1965), 1–12。本册取 MSC2020 28B20 的有限维紧值情形。[选择定理的原作者讲义](https://dml.cz/bitstream/handle/10338.dmlcz/700857/Toposym_02-1966-1_55.pdf) · [Aumann 原文](https://doi.org/10.1016/0022-247X(65)90049-1)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
