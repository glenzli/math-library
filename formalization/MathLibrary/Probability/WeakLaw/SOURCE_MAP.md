# 弱大数定律

[第七章教材](../../../../books/probability-and-statistics/07_weak_law_of_large_numbers.md)与[题解](../../../../books/probability-and-statistics/SOLUTIONS.md#第七章)取自 `69d5a5392614d70295f467300a6e35ebf3988b15`，教材树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。[来源索引](SOURCE_INDEX.jsonl)保留逐项行区间、SHA-256、声明、公理和习题配对。首批完成 12 项，含三个标准库对象、九个含本库证明的对象及其三道题解。另登记五个待形式化对象。

| 原文对象 | 形式化证据 |
| --- | --- |
| 7.1 | Mathlib 的 Borel 生成、有限交独立性、逐项可测变换及相同推送测度。积分背景对应简单函数公式、非负扩展积分、指标和实积分线性。 |
| 7.2、7.3 | Mathlib 的非负扩展单调收敛、有限值逼近、有限二阶矩判据，以及独立的 L² 变量的乘积可积性和期望分解。 |
| 7.4 | [SampleMean](SampleMean.lean) 在原概率空间上证明两两独立样本的和与均值的平方可积性，以及各自的期望和方差。 |
| 7.5 | [第二章尾界](../TailInequalityBoundaries.lean)和 Mathlib 给出正阈值的含边界 Markov 与 Chebyshev 界、零方差和概率一的结论。 |
| 7.6、7.7 | [SampleMean](SampleMean.lean) 证明严格与非严格尾部的依概率收敛判据，以及有限方差 IID 样本的定量弱律与均方误差。样本采用从零起算的前 `n` 项，尾界和精确均方误差适用 `n > 0`。收敛亦有两两独立版本。 |
| 7.8、7.9 | [BernoulliExamples](BernoulliExamples.lean) 核对真实乘积记录的统一尾界、公平万次的百分之一保证、参数端点，以及重复使用一个公平比特的反例。 |
| 练习 7.1、7.2 | [VarianceExercises](VarianceExercises.lean) 确定唯一最优权重 `4/5` 及其风险，并构造达到 Chebyshev 截断界的有限概率律。 |
| 练习 7.3 | [BernoulliExamples](BernoulliExamples.lean) 证明所选参数无关上界的最小整数门槛为 `5556`，再得到真实尾概率的统一保证。 |
| 7.10–7.12、练习 7.4–7.5 | 待完成收敛模式接口、均匀尖峰、成组的两两独立构造、二进区间指标序列。相关的样本均方误差等式已登记于 7.7。 |

[构建与复核说明](../../../README.md)适用于本目录。可从 `formalization/` 用 `python3 verify_sources.py --index MathLibrary/Probability/WeakLaw/SOURCE_INDEX.jsonl` 重放。
