# 特征函数、独立性与矩

[第九章教材](../../../../books/probability-and-statistics/09_characteristic_functions_and_moments.md)与[五道习题的配对题解](../../../../books/probability-and-statistics/SOLUTIONS.md#第九章)取自 `69d5a5392614d70295f467300a6e35ebf3988b15`，教材树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。[来源索引](SOURCE_INDEX.jsonl)逐项登记十一条编号正文对象、五道习题及题解，并记录原文范围、SHA-256、Lean 声明及其公理。复核版本为 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

| 教材对象 | 定义、结论及形式化证据 |
| --- | --- |
| 9.1 | [CharacteristicLaws](CharacteristicLaws.lean) 给出实际推送律的复积分及实部、虚部公式。指数的模恒为一，因此任意实值读数都可计算特征函数。一般 Borel 函数的换元复用 Mathlib。 |
| 9.2、9.3 | Bochner 支配收敛适用于复值读数。原点归一化、模上界及连续性由 Mathlib 的特征函数声明直接给出。 |
| 9.4、9.5 | Mathlib 的有限交概率刻画独立性。逐项可测变换保留独立，有限乘积的积分分解适用于复值函数，[CharacteristicLaws](CharacteristicLaws.lean) 补齐包含零尺度的仿射公式。 |
| 9.6、9.7 | [BinomialPoisson](BinomialPoisson.lean) 用真实 Bernoulli 试验乘积给出计数特征函数，计算频率 `π` 的奇偶概率差。正次数的公平试验奇偶各半，同一公平读数复制两份时乘积公式在 `π` 处失效。 |
| 9.8 | [MomentLimits](MomentLimits.lean) 以有限测度下的 `L²` 向 `L¹` 蕴含给出绝对一阶矩，并在实际推送律上复用可微性与一般 Taylor 定理，得到原空间的一阶矩、二阶矩及复余项。 |
| 9.9 | [HeavyTail](HeavyTail.lean) 以 `n+1` 枚举正整数幅值，配独立公平符号构造原对称律。证明逐点质量、绝对一阶矩、均值零、无穷二阶矩以及实部差商发散。 |
| 9.10 | Mathlib 给出正方差的正态密度及归一化、零方差的 Dirac 点质量、实际仿射推送和精确特征函数。一般正态律参数 `v` 对应教材的 `σ²`。 |
| 9.11 | [MomentLimits](MomentLimits.lean) 在原 IID 样本上证明标准化前缀和的特征函数逐点极限。零方差时在同一个概率一事件上所有中心化前缀和均为零。 |
| 练习 9.1 | [IntegerInversion](IntegerInversion.lean) 用整周期积分回收任意整数原子，包括取不到的目标整数。两枚实际独立公平骰子经同一积分留下六个有序记录，概率 `1/6`。 |
| 练习 9.2 | [LatticeSupport](LatticeSupport.lean) 给出模取等、单位相位为常数和满概率格点集合的等价，涵盖频率符号与 Bernoulli 参数两端。 |
| 练习 9.3 | [DependentTable](DependentTable.lean) 在原九点联合表上验证两个均匀边缘、五个和原子、依赖见证和所有频率的乘积等式。 |
| 练习 9.4 | [MomentLimits](MomentLimits.lean) 由独立副本差的推送律读出模平方和方差，证明零方差对应实际以均值为原子的点质量。 |
| 练习 9.5 | [BinomialPoisson](BinomialPoisson.lean) 在 `n > r` 时使用真实参数 `r/n` 的 Bernoulli 计数，有限个其余下标用截断参数定义。逐点极限等于实际 Poisson 律的特征函数，参数零时集中于零。 |

[构建与复核说明](../../../README.md)适用于本目录。在 `formalization/` 中运行 `python3 verify_sources.py --index MathLibrary/Probability/CharacteristicFunctions/SOURCE_INDEX.jsonl` 可重放来源哈希、声明和公理。
