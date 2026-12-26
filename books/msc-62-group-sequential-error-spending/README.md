# 组序贯检验的错误率花费

若观测按批次到达，可以预先安排若干次查看，并在证据达到边界时提前停止。本书证明高斯独立增量模型的有限边界递归，按信息比例分配误拒额度，并计算功效和平均样本量。预设查看点与检验边界属于 MSC2020 62L05 的序贯统计设计。[MSC2020 分类，第 167 页](https://msc2020.org/MSC_2020.pdf#page=167)

## 先修

需要正态线性组合、条件概率和积分。统计假设检验教材的置信序列和序贯似然比可作相邻阅读。本书研究预先指定的有限查看时点和只设上边界的正态位置模型。

[可随时读取的置信序列](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/statistical-hypothesis-testing/14_anytime_evidence_and_confidence_sequences.md) · [序贯似然比和超越量](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/statistical-hypothesis-testing/18_sequential_likelihood_ratio_and_overshoot.md)

## 已写正文

1. [两次查看的数据怎样合在一起](01_gaussian_increments_and_finite_boundaries.md)。从独立批次推导累计统计量的相关性，递归计算首次过界并证明精确边界存在。
2. [把误拒概率分给多少次查看](02_information_spending_power_and_sample_size.md)。用信息比例制定花费规则，计算功效和平均用量，并证明逐次沿用单次水平会增大误拒概率。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　双侧边界与提前停止的不同原因 | 给两侧与无效停止分别定义路径事件，再修改密度递归与用量计算。 |
| 04　信息量估计与近似正态增量 | 研究信息比例由估计而来时，哪些有限校准结论需要额外条件。 |
| 05　到达结局后的区间报告 | 反演与停止规则一致的检验，比较固定样本和序贯样本的区间。 |

离散查看边界与误拒额度分配的经典论文见下。这里使用合成读数的已知方差位置模型，直接证明精确概率并给出可手算的例子。[Lan 与 DeMets，1983，Biometrika 70，659–663](https://doi.org/10.1093/biomet/70.3.659)
