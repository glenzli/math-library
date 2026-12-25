# 分布函数与依分布收敛

[第八章教材](../../../../books/probability-and-statistics/08_distribution_functions_and_weak_convergence.md)与[配对题解](../../../../books/probability-and-statistics/SOLUTIONS.md#第八章)取自 `69d5a5392614d70295f467300a6e35ebf3988b15`，教材树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。[来源索引](SOURCE_INDEX.jsonl)登记十二个正文对象、五道习题和配对题解。十二个正文对象和五对题解均已覆盖。

| 原文对象 | 形式化证据 |
| --- | --- |
| 8.1–8.3 | Mathlib 的测度类型、可数可加、有限质量和实数闭半线 CDF。测度从上连续保留有限质量条件。 |
| 8.4 | Mathlib 的 CDF 单调性、右连续性和双尾极限，及[第六章](../ContinuousDistributions/DensityCDF.lean)的左极限、跳跃和半开区间概率公式。 |
| 8.5–8.6 | [CdfLimits](CdfLimits.lean) 定义极限 CDF 连续点上的收敛，使用半线的零质量边界连接概率测度弱收敛，并核对常量读数的零门槛以及严格阶跃的逐点极限。 |
| 8.7 | [UniformGridCDF](UniformGridCDF.lean) 计算实际网格推送测度的闭门槛概率、floor 公式和朝连续均匀律的误差界。 |
| 8.8–8.9 | [第七章](../WeakLaw/SampleMean.lean)的严格误差尾判据，[CdfProbabilityBridge](CdfProbabilityBridge.lean)的实际 CDF 夹逼，以及 [CdfLimits](CdfLimits.lean) 中依概率收敛的分布结论。 |
| 8.10–8.11 | Mathlib 的实值概率律 CDF 等价判据，以及几乎处处相等推出同分布。 |
| 8.12 | [OppositeReadings](OppositeReadings.lean) 计算真实公平符号的 CDF，证明符号翻转的推送律一致，而严格误差超过一的事件概率为一。 |
| 练习 8.1 | [CentralAtomMixture](CentralAtomMixture.lean) 构造实际混合律，计算分段 CDF、唯一跳跃及两个区间的精确概率。 |
| 练习 8.2 | [AlternatingPerturbations](AlternatingPerturbations.lean) 比较实际三点律的门槛，在连续点证明比较最终稳定，在零门槛算出不同的奇偶极限。 |
| 练习 8.3 | [CdfProbabilityBridge](CdfProbabilityBridge.lean) 在确定性极限两侧控制原概率空间的尾部误差。 |
| 练习 8.4 | [RoundedUniformCoupling](RoundedUniformCoupling.lean) 按实际均匀测度计算含不同端点的网格纤维，证明两读数同分布，并核对直接与反射读数的不同概率收敛行为。 |
| 练习 8.5 | [UniformCdfLimit](UniformCdfLimit.lean) 用有限门槛和两侧尾部控制全实线的 CDF 误差上确界，并证明常量校准例的上确界恒为一。 |

从 `formalization/` 运行 `python3 verify_sources.py --index MathLibrary/Probability/WeakConvergence/SOURCE_INDEX.jsonl` 可重放来源和逐声明公理。构建要求见[形式化说明](../../../README.md)。
