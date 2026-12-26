# 模糊聚类

模糊 $c$-means 允许同一个样本以不同程度属于多个簇。给定样本、簇中心和指数，可以由平方距离目标算出隶属度，再按幂权重更新中心。本书证明两种块更新的最优性，处理零距离与空簇，并给出交替下降的收敛条件。主题归入 MSC2020 62H86。[MSC2020 分类，第 166 页](https://msc2020.org/MSC_2020.pdf#page=166)

## 先修

读者需要欧氏内积、凸组合、单纯形、有限维紧性和一元凸函数。分级集合与隶属度的背景可参照模糊关系教材。若需要讨论来自随机模型的后验分配，可接读潜变量教材中的有限标签模型与 EM。
[模糊关系与分级推断](https://github.com/glenzli/math-library/blob/ee03726caa2aec0160687010d3f35ae947cdbc9b/books/msc-94-fuzzy-relations-and-inference/README.md) · [有限潜标签的 EM](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/latent-variable-models/04_finite_latent_em_and_likelihood_bounds.md)

## 已写正文

1. [一个样本怎样分给几个簇](01_memberships_and_weighted_centers.md)。证明固定中心的严格凸分配，给出零距离时全部最优分配和空簇时的中心自由度。
2. [交替下降能保证什么](02_alternating_descent_and_cluster_points.md)。推导一轮改进量，证明非退化紧轨迹上的聚点分块最优，并用对称例子核对固定点与联合最优的差别。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　不同特征尺度与度量 | 比较共同正定二次型和坐标缩放怎样改变距离、隶属度及最优中心。 |
| 04　退化轨迹与额外约束 | 研究中心碰到数据、候选更新不唯一或受到边界约束时，哪些下降、驻留和收敛结论可以保留。 |
| 05　簇数和分配结果的比较 | 讨论重复中心、样本扰动及多种初始位置，说明应怎样区分目标值、解的稳定性和数据本身的结构。 |

经典平方距离算法见 Bezdek、Ehrlich 与 Full 的原始论文。当前两章的最优分配、主张的聚点结论及边界反例均给出书内证明。[Bezdek、Ehrlich、Full，1984，Computers & Geosciences 10，191–203](https://doi.org/10.1016/0098-3004(84)90020-7)
