# 弱大数定律

[第七章教材](../../../../books/probability-and-statistics/07_weak_law_of_large_numbers.md)与[五道题的解答](../../../../books/probability-and-statistics/SOLUTIONS.md#第七章)取自 `69d5a5392614d70295f467300a6e35ebf3988b15`，教材树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。[来源索引](SOURCE_INDEX.jsonl)登记全部十二个编号正文对象、五道习题及配对题解，并补充开篇关于连续变量单点事件的段落。每条记录包含原文范围、SHA-256、证明声明与使用的公理。

| 原文对象 | 形式化证据 |
| --- | --- |
| 开篇单点事件 | [UniformCounterexamples](UniformCounterexamples.lean) 复制同一个连续均匀读数。所有单点上的乘法等式成立，半区间事件辨别出依赖。 |
| 7.1 | Mathlib 的 Borel 生成、有限交独立性、逐项可测变换及相同推送测度。积分背景对应简单函数公式、非负扩展积分、指标和实积分线性。 |
| 7.2、7.3 | Mathlib 的非负扩展单调收敛、有限值逼近、有限二阶矩判据，以及独立的 L² 变量的乘积可积性和期望分解。 |
| 7.4 | [SampleMean](SampleMean.lean) 在原概率空间上证明两两独立样本的和与均值的平方可积性，以及各自的期望和方差。 |
| 7.5 | [第二章尾界](../TailInequalityBoundaries.lean)和 Mathlib 给出正阈值的含边界 Markov 与 Chebyshev 界、零方差和概率一的结论。 |
| 7.6、7.7 | [SampleMean](SampleMean.lean) 证明严格与非严格尾部的依概率收敛判据，以及有限方差 IID 样本的定量弱律与均方误差。样本采用从零起算的前 `n` 项，尾界和精确均方误差适用 `n > 0`。收敛亦有两两独立版本。 |
| 7.8、7.9 | [BernoulliExamples](BernoulliExamples.lean) 核对真实乘积记录的统一尾界、公平万次的百分之一保证、参数端点，以及重复使用一个公平比特的反例。 |
| 7.10、7.11 | [ConvergenceModes](ConvergenceModes.lean) 建立概率一事件与几乎处处收敛的等价，定义均方收敛并通过平方误差的 Markov 界推出依概率收敛。几乎处处收敛的对应蕴含复用 Mathlib。 |
| 7.12 | [UniformCounterexamples](UniformCounterexamples.lean) 沿用[第六章的均匀律](../ContinuousDistributions/UniformExamples.lean)。尖峰在每个正位置只出现有限次，均方误差恒为一。[ConvergenceModes](ConvergenceModes.lean) 还证明了 7.7 的 IID 均值确实均方收敛。 |
| 练习 7.1、7.2 | [VarianceExercises](VarianceExercises.lean) 确定唯一最优权重 `4/5` 及其风险，并构造达到 Chebyshev 截断界的有限概率律。 |
| 练习 7.3 | [BernoulliExamples](BernoulliExamples.lean) 证明所选参数无关上界的最小整数门槛为 `5556`，再得到真实尾概率的统一保证。 |
| 练习 7.4 | [XorBlocks](XorBlocks.lean) 从独立公平输入构造连续三位组，证明成对独立与三位全零的反例，以及样本均值的精确矩、尾概率界和依概率收敛。 |
| 练习 7.5 | [Typewriter](Typewriter.lean) 核对正整数的唯一二进分块和半开区间的长度。平方误差趋于零，而每条支持内的路径在任意晚仍取到零和一。 |

[构建与复核说明](../../../README.md)适用于本目录。可从 `formalization/` 用 `python3 verify_sources.py --index MathLibrary/Probability/WeakLaw/SOURCE_INDEX.jsonl` 重放。
