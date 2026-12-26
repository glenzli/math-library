# 排序与选择

试验尚未开始时，怎样确定每个方案应测多少次，才能以给定把握选中真实均值最大的方案？本书从独立正态样本均值出发，计算一次固定样本试验的正确选择概率，找出无差别区之外的最不利均值构型，并反推出整数样本量。

本书对应 MSC2020 的 62F07。预备知识包括独立正态变量的线性组合、条件概率和单调积分估计。另有教材以已选赢家为条件构造区间，其出发点是已经观察到全组读数。[《概率论与数理统计》第 19 章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/19_exact_normal_confidence_and_prediction.md)、[《统计假设检验》第 16 章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/statistical-hypothesis-testing/16_selective_inference_for_gaussian_winners.md)

## 正文

1. [第一章　在采样前计算选对最优总体的概率](01_normal_probability_of_correct_selection.md)
2. [第二章　把选对的把握换成样本量](02_indifference_zone_and_sample_size.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 从挑一个赢家到保留一个候选集合。定义成功事件并比较集合大小。
4. 未知方差下的两阶段样本量。把预试验得到的尺度纳入保证。
5. 共享环境的试验。用同一环境下的配对或相关读数减少比较误差。
6. 非正态模型下的排序。评估离散并列、尾部假设和渐近误差。
7. 根据结果继续分配样本。用明确的停止与错误控制条件连接序贯选优。

Bechhofer 的原文把已知方差的正态排名作为固定样本决策问题。本书的前两章从“只选一个真实最大均值”的目标出发，自证条件积分、最不利配置与样本量反演。[Bechhofer（1954）](https://doi.org/10.1214/aoms/1177728845)
