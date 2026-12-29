# 《数值分析》命题 10.4

[ColumnWeights.lean](ColumnWeights.lean) 对应原书修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的命题 10.4。[SOURCE_INDEX.jsonl](SOURCE_INDEX.jsonl) 保存原文片段哈希、稳定锚、实际 Lean 声明和公理依赖。

实际 Romberg 递推只依赖当前列使用的原始行。对这些值作 Lagrange 插值，复用此前证明的偶幂消项，可得到原书的权重乘积。交替符号给出绝对权重和的闭乘积，也构造了取等的独立输入扰动。对闭乘积取对数后用几何级数得到 `exp (8 / 9)` 上界。扰动上界的算术模型是精确的线性组合。
