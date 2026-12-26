# 分区与群组分离的数学

同一批带标签的记录可以按不同粒度分成若干单元。记录与标签保持原样，改变单元的边界就能改变两组的差异指数。反过来，即使标签是随机分配的，单元较小也能产生较大的观测差异。本书用合成计数研究这两类变化。

## 阅读顺序

1. [合并单元会抹去多少差异](01_dissimilarity_and_aggregation.md)把两组差异指数写成总变差，计算合并单元时损失的量和等号条件。
2. [从粗分区到细分区，多读出了多少标签信息](02_multigroup_entropy_and_refinement.md)从多组计数计算熵差，将其分解为粗分区之间的量与粗单元内部的量。
3. [随机摆放也会产生多大的分离指数](03_fixed_margin_random_allocation.md)固定标签总数和单元容量，用超几何分布计算指数的有限样本基线。

每章的练习附有[完整解答](SOLUTIONS.md)。需要的先修知识是有限集合、基本计数、分数与对数。熵和互信息的通用理论可参照《信息论的数学基础》第一、二章。

## 延伸阅读

- 两组差异指数的经典分析见 O. D. Duncan 与 B. Duncan，《American Sociological Review》20 卷 2 期，1955 年，第 210–217 页。[A Methodological Analysis of Segregation Indexes](https://doi.org/10.2307/2088328)
- 多组指标与信息量的比较见 S. F. Reardon 与 G. Firebaugh，《Sociological Methodology》32 卷，2002 年，第 33–67 页。[Measures of Multigroup Segregation](https://doi.org/10.1111/1467-9531.00110)

本册的有限分区与随机分配模型属于 MSC2020 91D10 的一个专题，差异指数与熵差的测量问题关联 91C05。[MSC2020 分类表](https://files.sciengine.com/gridfs/1628689295520825344/MSC2020-MathematicalReviewsandzbMATH.pdf#page=143)

[CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)
