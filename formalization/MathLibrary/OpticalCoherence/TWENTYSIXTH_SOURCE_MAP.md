# 数学光学相干性：第二十六批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前二十五批与共享入口不动。

**2 个完整新增原文对象**：推论25.2、习题25.3及完整题解。所有结论使用真实实际概率 measure 而非虚拟矩统计模型。

- `FiniteCubeMomentUniqueness.lean`：闭单位立方体上的真实多变量连续单项式子代数、线性张成、点分离、实际积分连续线性泛函；真实 Stone-Weierstrass 与测度唯一性，证明任意两个立方体概率 measure 的全部混合多项式矩相同即真实 measure 相等。
- `FiniteGaussianIntensityLaw.lean`：真实强度随机向量、连续指数映射与可测 log 逆、真实 map 积分等式；非负权真实联合 Laplace 确定实际联合分布，结合定理25.1/主子式恢复得实际有标签概率分布 iff 所有同名主子式。完整习题25.3 四读数、真实均值、主子式、模长、归一化模与实际符号反转的相位歧义。

源文逐字跨度、哈希、题解配对和声明、公理见 `TWENTYSIXTH_SOURCE_INDEX.jsonl`；锚 `../../source-anchors/book-mathematical-optical-coherence/26-gaussian-intensity-law.md`。
