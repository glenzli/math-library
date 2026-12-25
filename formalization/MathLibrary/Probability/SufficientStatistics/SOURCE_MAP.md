# 充分统计量与无偏估计

[第十一章教材](../../../../books/probability-and-statistics/11_sufficient_statistics_and_unbiased_estimation.md)和[配对题解](../../../../books/probability-and-statistics/SOLUTIONS.md#第十一章)均取自 `69d5a5392614d70295f467300a6e35ebf3988b15`，教材树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。[来源索引](SOURCE_INDEX.jsonl)冻结八条编号正文、两个独立例证和五组题解的范围及哈希。复核版本为 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

| 原文 | 形式化证据 |
| --- | --- |
| 11.1、11.2 | [FiniteCriterion](FiniteCriterion.lean) 用实际有限 PMF 定义统计量的纤维和共同条件质量表。条件概率仅在参数下的正质量组参与充分性，并严格证明零质量边界和因子分解的双向等价。 |
| 11.3 | [BernoulliSufficiency](BernoulliSufficiency.lean) 重用独立试验的实际有序乘积律，计算单点似然、二项计数、实际纤维基数和条件质量。 |
| 11.4 | [FiniteOptimality](FiniteOptimality.lean) 连接统计量组内平均与测度论条件期望，证明任意规则的精确保均值和平方风险差，以及等号的几乎处处刻画。 |
| 11.6、11.7 | [FiniteOptimality](FiniteOptimality.lean) 证明有限完备性的两种定义等价，并用共同条件分布和完备性得到逐参数方差最优和等号条件。 |
| 11.8、练习 11.4 | [BinomialCompleteness](BinomialCompleteness.lean) 把实际期望写为多项式。正参数的 odds 遍历正数。在受限内点参数族中，至少有 `n+1` 个不同参数正是完备性的条件。反向利用在所有实际允许点处取零的首一多项式。 |

红黄灯三点例证、异参数试验反例、例题 11.5 以及练习 11.1、11.2、11.3、11.5 在索引中保留原文范围、已知接口和待证结论。

从 `formalization/` 运行 `python3 verify_sources.py --index MathLibrary/Probability/SufficientStatistics/SOURCE_INDEX.jsonl` 可重放来源哈希与逐声明公理。构建要求见[形式化说明](../../../README.md)。
