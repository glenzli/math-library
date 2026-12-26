# 统计图像分割

一幅合成图的像素有待恢复的材料标签和带噪的灰度。本书从两类高斯密度推导逐像素 Bayes 标签，再在有限邻接图上加入分界代价，证明二元整图 MAP 怎样精确化为最小割。本路线对应 MSC2020 62H35 的统计图像分析入口。[MSC2020 分类，第 166 页](https://msc2020.org/MSC_2020.pdf#page=166)

## 先修

需要条件密度、Bayes 公式和有限图，正文定义所用的有向割及次模表。高斯随机场一章提供连续变量的邻接图背景。这里图的顶点取二元标签，观测密度仍为高斯。

[连续概率密度](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/06_continuous_probability_densities.md) · [高斯马尔可夫随机场](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/spatial-statistics/12_gaussian_markov_random_fields.md)

## 已写正文

1. [单看灰度怎样给像素分组](01_gaussian_pixel_labels.md)。证明独立模型的后验判别，同方差得到一个分界点，异方差可让两侧尾部指向同一标签。
2. [相邻像素怎样一起决定标签](02_binary_map_and_graph_cuts.md)。证明 MAP 能量与割容量逐项相等，讲解次模边表的表示条件和负边反例。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　已知标签、相邻权重和分割稳定性 | 推导有限容量足够实现硬约束的界，比较权重变化时最优标签与割容量的变化。 |
| 04　学习灰度分布与边权 | 从有标签的训练像素估计类别密度，区分条件似然、后验模型和分割误差。 |
| 05　多个标签和边缘不确定性 | 研究二元子问题能给多类优化提供哪些信息，比较最大后验图与逐像素可靠性。 |

图割分割的经典构造与能量表示的系统条件可参照以下论文。本书已写部分对二元邻接模型给出直接证明。[Boykov 与 Jolly，ICCV 2001](https://pages.cs.wisc.edu/~dyer/ai-qual/boykov-iccv01.pdf) · [Kolmogorov 与 Zabih，IEEE TPAMI 2004](https://www.cs.cornell.edu/~rdz/Papers/KZ-PAMI04.pdf)
