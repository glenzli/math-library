# 稳健统计

本书从具体例子进入稳健统计，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [少量任意污染怎样移动中位数](01_introduction_to_robust_statistics.md)
2. [截尾均值如何平衡抗污染和中心估计](02_robust_location_trimming.md)
3. [把极端残差截平后中心方程还会有几个解](03_bounded_location_score.md)
4. [多维数据的中位数为什么不能逐坐标独立取](04_geometric_median_optimality.md)
5. [让一个点反复向加权中心移动，为什么会收敛](05_smoothed_geometric_median_descent.md)
6. [污染样本下的 Huber 位置](06_robust_huber_contamination_location.md)
7. [稳健地量一组数据有多散](07_median_absolute_deviation.md)
8. [用两点斜率估计一条稳健的直线](08_theil_sen_regression.md)
9. [残差已经截平，为什么一个远点还能拉偏整条线](09_robust_regression_high_leverage.md)
10. [最小截尾二乘能承受多少整条记录被替换](10_least_trimmed_squares_breakdown.md)
11. [先在小组内取均值，再让多数小组投票](11_block_median_of_means.md)
12. [用稳健的方向方差拼回一张协方差矩阵](12_robust_covariance_from_directional_blocks.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

位置估计之后，第七、八章分别处理尺度与固定设计回归；第九章区分响应残差与设计高杠杆，给有限污染下的局部曲率控制；第十章建立一般位置条件下最小截尾二乘的精确替换阈值。

第十一章用分块均值中位数区分抽样波动与任意替换，并在混合污染模型举出不可识别的均值。第十二章用稳健方向平方均值恢复协方差，区分统计保证、优化代价及未正确居中带来的偏差。
