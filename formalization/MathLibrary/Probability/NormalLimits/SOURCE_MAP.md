# 从特征函数到二项分布的正态极限

[第十章教材](../../../../books/probability-and-statistics/10_de_moivre_laplace_from_characteristic_functions.md)与[配对题解](../../../../books/probability-and-statistics/SOLUTIONS.md#第十章)均取自 `69d5a5392614d70295f467300a6e35ebf3988b15`，教材树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。[来源索引](SOURCE_INDEX.jsonl)登记八条编号正文与五份配对题解。已验证七条正文及练习 10.3、10.4。

| 原文对象 | 形式化证据 |
| --- | --- |
| 10.1 | Mathlib 的特征函数积分与独立和乘积公式，[第八章](../WeakConvergence/CdfLimits.lean)的连续点 CDF 定义，以及 [CdfWeakEquivalence](CdfWeakEquivalence.lean) 建立的弱拓扑等价。 |
| 10.2 | [CdfWeakEquivalence](CdfWeakEquivalence.lean) 通过紧性和稠密的共同连续点把 CDF 收敛转换成弱收敛。[LevyLimit](LevyLimit.lean) 从零点连续性推出存在且唯一的极限律，并证明整列收敛。已知目标律的特征函数极限判据复用 Mathlib。 |
| 10.3 | [ImaginaryExponentialBound](ImaginaryExponentialBound.lean) 在实参数路径上逐次积分，得到适用于所有实输入的三阶余项界和精确的系数 `1/6`。 |
| 10.4、10.5 | Mathlib 的正态密度和特征函数，以及复数近一的幂极限定理。 |
| 10.6 | [BernoulliPhase](BernoulliPhase.lean) 控制标准化单项的三阶余量。[StandardizedBinomial](StandardizedBinomial.lean) 用真实有限乘积律和二项读数建立固定参数的正态极限。 |
| 10.8 | [RareBinomial](RareBinomial.lean) 计算真实变参数二项计数在两个负阈值的同一极限，由标准正态 CDF 的严格单调性排除该极限。 |
| 练习 10.3 | [UniformEscape](UniformEscape.lean) 从实际归一化 Lebesgue 限制计算特征函数，证明点态极限在零处不连续，并排除任何实值分布极限。 |
| 练习 10.4 | [BernoulliPhase](BernoulliPhase.lean) 把标准差发散转为余量消失，检验参数 1/√n。[StandardizedBinomial](StandardizedBinomial.lean) 对实际逐行二项律给出变参数版本。 |
| 10.7、练习 10.1、10.2、10.5 | 已锁定原文与题解。公平硬币精确概率、移动门槛和方差为一的退化极限仍待证明。 |

从 `formalization/` 运行 `python3 verify_sources.py --index MathLibrary/Probability/NormalLimits/SOURCE_INDEX.jsonl` 可重放冻结来源和逐声明公理。项目构建入口见[形式化说明](../../../README.md)。
