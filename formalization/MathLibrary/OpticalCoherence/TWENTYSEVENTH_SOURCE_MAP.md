# 数学光学相干性：第二十七批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前二十六批与共享入口不动。

**2 个完整新增原文对象**：习题25.2、25.4与各自完整题解。均为真实有限 Gaussian 概率和实际矩阵恒等式。

- `GaussianDegeneratePair.lean`：原二维退化例，真实二阶det0、真实Laplace；实际 Hilbert covariance 残差零模推真实场及强度几乎必然线性关系。严格实际正方差单投影实虚正态独立/指数能量律，第一路真实 Exp(1)、任意权重实际加权强度比例，完整25.2题解。
- `GaussianTotalEnergyExamples.lean`：原两矩阵的真实酉 Hadamard 共轭及精确det、实际等权Laplace；将范数实际嵌成单坐标并保持二阶可积，真实总强度 measure 的 Laplace 唯一性，真实总分布相同，第一坐标实际均值3与2、不同的有标签联合分布。完整25.4题解。

源文逐字跨度、哈希、原题解配对与声明、公理见 `TWENTYSEVENTH_SOURCE_INDEX.jsonl`；锚 `../../source-anchors/book-mathematical-optical-coherence/27-gaussian-two-coordinate-examples.md`。
