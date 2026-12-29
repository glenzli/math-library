# 《数值分析》第八章 Hermite 插值

固定原书修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`。源位置、摘录哈希及 Lean 声明的公理依赖见 [SOURCE_INDEX.jsonl](SOURCE_INDEX.jsonl)。

- 第 119 行，Hermite 插值存在唯一性。对应 [Interpolation.lean](Interpolation.lean) 中的 `existsUnique_hermite_interpolant`。用同维线性映射的单射与满射等价证明存在性，用重根和互素乘积的整除性证明单射。
