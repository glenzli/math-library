# 流式分位数摘要

一批加权观测如果全都保留，分位数查询只需排序并累加权重。观测分散在多个批次、或随着时间不断到来时，可以把一段相邻的值合在同一个代表点上。这样的压缩改变了部分门槛的累计秩。要连续合并并压缩，必须算明白每一层的秩误差还剩多少，以及查询结果在原始分位数之间如何定位。

本书对应 MSC2020 的 62R07（大数据与数据科学的统计问题）。预备知识包括经验分布函数、广义逆和有限加权求和。分布函数的概率背景可见[《概率论与数理统计》第八章](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/probability-and-statistics/08_distribution_functions_and_weak_convergence.md)。抽样波动怎样传给分位数可另见[《经验过程》第四章](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/empirical-processes/04_quantile_linearization.md)。

## 正文

1. [第一章　移动一桶质量会改变哪些秩](01_weighted_empirical_ranks_and_bucketing.md)
2. [第二章　合并与再压缩时怎样支付秩误差](02_budgeted_merging_and_binary_levels.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。首两章以确定性误差为准，二进层空间界按存储的加权记录数计，误差额度随经过的层数累积。

## 后续阅读路线

3. 不预先知道流长时的预算分配。比较不同可和的逐层额度怎样改变记录数。
4. 尾部分位的相对秩。比较同一个绝对秩误差在中位数和极端尾部的影响。
5. 比较模型下的复杂度。精确区分加权记录数、比较次数与字长条件。
6. 随机化压缩。把单次秩扰动与多层失败概率的控制分开。

并行摘要的不同合并要求、分位数摘要及相应复杂度结果，可对照以下论文。这里的确定性分桶和逐层预算均在正文中直接证明。[Agarwal、Cormode、Huang、Phillips、Wei 与 Yi, Mergeable Summaries, 2013](https://www.cs.ox.ac.uk/people/graham.cormode/pubs/html/AgarwalCormodeHuangPhillipsWeiYi13.html)
