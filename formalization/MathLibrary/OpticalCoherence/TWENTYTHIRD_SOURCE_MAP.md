# 数学光学相干性：第二十三批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前二十二批与共享入口不动。

**2 个完整新增原文对象**：定理24.2、习题24.5及完整题解。0 新 partial、0 mathlib-only。

- `PSDTraceDeterminant.lean`：用真实正本征值的严格 log 不等式证明迹标准化后的实际 determinant≤1、等号 iff 全谱为1；真正有限复 Hermitian PSD/PD 矩阵经实际谱因子实现该归一化，真实 trace 匹配维数推出对任意真实 PSD 的全局 determinant 最大唯一。
- `SymmetricCycleCompletion.lean`：原真实四阶矩阵，通过实际 Walsh 酉矩阵完整谱对角化、真实正定域、det 公式与实际逆。显式候选 h 真实满足 h(1+h)=2η²、真 PD，实际未测位置逆元素严格零，对所有真实 PSD 竞争者实际 tr(Q⁻¹T)=4，从上述定理获两个任意复未知边的全局最大唯一。η=1/2 的实际两种补全正定且精确 determinant，按真实最大唯一严格比较。采用独立谱/迹证明；未把原文 Jacobi/Hessian 或导数公式另计已形式化。

完整来源、哈希、原题解配对及声明、公理在 `TWENTYTHIRD_SOURCE_INDEX.jsonl`；局部锚 `../../source-anchors/book-mathematical-optical-coherence/23-symmetric-cycle-maxdet.md`。
