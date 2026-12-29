# 数学光学相干性：第二十四批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前二十三批及共享入口不动。

**2 个完整纯代数原文对象**：式25.2的行列式展开恒等式、式25.3的主子式读取恒等式（均仅行列式部分）。没有证明定理25.1的概率等式、推论25.2的分布充要性，也没有将这些计为新增 proved。无配对习题新增。

- `PrincipalMinorExpansion.lean`：真实有限复矩阵、实际主子矩阵行列式及多线性展开，实际转置、选定行集合后真实分块行列式。
- `PrincipalMinorExtraction.lean`：真实指示向量、实际包含关系的有限交替和、补集双射和换序，完整系数恢复及两个实际行列式多项式等价的判断；空集、单元素、两元素及 Hermitian 模平方公式。

源文逐字跨度、哈希与声明、公理见 `TWENTYFOURTH_SOURCE_INDEX.jsonl`；锚 `../../source-anchors/book-mathematical-optical-coherence/24-principal-minor-expansion.md`。
