# 数学光学相干性：第二十五批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前二十四批及共享入口不动。

**1 个完整新增原文对象**：真实概率定理25.1。另完成先前纯代数式25.2、25.3 到真实 Laplace 倒数的数学桥接，不重复计数；联合分布的充要性推论25.2尚未证明。

- `FiniteProperGaussianWeighted.lean`：真实有限实向量 Gaussian law、坐标中心和非共轭零二阶矩给出实际 proper Hilbert Gaussian。真实 CLM 加权场、行共轭协方差实际积分公式、列协方差实际 Hermitian PSD 及与 Hilbert 协方差算子的等价、对角平方根和真实范数平方。
- `FiniteGaussianLaplaceDeterminant.lean`：真实有限酉谱、Hilbert 特征基、正模独立指数能量的严格实际 Laplace product 并纳入零模；真实行列式的酉谱/转置/Sylvester 交换恒等式，真实概率 Laplace 等于其倒数，分母严格正实数。实际源所有中心、proper、联合 Gaussian 条件与真实任意非负权参数，不要求原坐标独立，不另假设协方差可逆。附实际 Laplace 倒数的主子式展开和精确系数恢复。

源文逐字跨度、哈希和声明、公理见 `TWENTYFIFTH_SOURCE_INDEX.jsonl`；锚 `../../source-anchors/book-mathematical-optical-coherence/25-gaussian-laplace-determinant.md`。
