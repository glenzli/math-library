# 《点集拓扑》Gδ 集中的零点集

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 189 章引理 189.1（第 17–23 行，零点集定义见第 11–15 行）。
原文件 SHA-256 `204fed6086eedfe637edd1bba5d69f5910dbb98d12f765de1effa51d2d451009`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
的结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`，也与当前稿源逐字一致。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [GDeltaZeroSet.lean](../GDeltaZeroSet.lean) 对应
[稳定锚 h-521e8c3a8e69cb3b](../../../source-anchors/topology-gdelta-zero-set/01-gdelta-zero-set.md)。
公开定理 `exists_zeroSet_subset_of_gdelta` 对每个 Gδ 集中的指定点给出连续实值函数
及逐点单位区间值域约束，明确要求该点为零且全零点集包含于给出的 Gδ 集合。
只需正规、T₁ 假设；已经在实际 Lean 临时例子中检查原文紧 Hausdorff
（`CompactSpace`、`T2Space`）假设可直接调用该定理。

复用 Mathlib `IsGδ.eq_iInter_nat`、Urysohn 分离引理及函数无穷级数连续性结论，
实际构造可数多个分离指定点与开集补的单位区间值函数，使用正几何权重
`1/2/2^n`（指标从 0 起）求和。通过逐项非负、统一可和上界及级数和比较，
证明和函数连续且在单位区间，指定点处为零；对不在 Gδ 集内的任一点，
至少一个级数项等于严格正的权重，因此其和非零。原 Gδ 集不必闭，
也不要求它自身等于该零点集。Mathlib 已有关于紧 Gδ 集本身为连续函数特定水平集的
相关 Urysohn 引理，但它要求 Gδ 集紧，不直接涵盖任意不闭的 Gδ 集中每个指定点
的零点集包含结论。此处不重复该库结论或重写底层分离、几何级数定理。
仅计引理 189.1，未计相邻定理或习题。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实 Lean 模块编译及隔离 `lake build MathLibrary.Topology.GDeltaZeroSet` 成功。
共享 `verify_sources.py` 在隔离项目校验一个原文对象的双哈希及公开 Lean 定理的
类型与传递公理，只有标准的 `propext`、`Classical.choice`、`Quot.sound`。
无 `sorry`、`admit` 或人为添加公理。原教材假设的 Lean 临时调用亦真实通过。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功：一个锚、一个公开声明匹配，零未知锚、
零漂移，一个构建通过。依赖查询成功，不将锚点匹配本身视为数学语义证明。
本次仅形成独立 Lean 模块及来源对齐资料，不改变原文或共享导出入口。
