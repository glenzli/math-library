# 数学光学相干性：第十七批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前十六批及共享入口保持不动。纯数学复 Hermitian PSD 矩阵及 Hilbert 空间几何。

**2 个完整新增原文对象**（定理23.1，习题23.4与精确配对题解），0 新 partial、0 mathlib-only。

- `GramGluing.lean`：从实际 Gram 相等证明两实际线性系数映射相同范数和核，通过真实商空间及像空间构造线性等距同构；证实际公共向量对应、Hilbert L² 直和中实际正交投影和剩余的全部内积保持。
- `GramBlockCompletion.lean`：通过实际谱因子的 Gram 向量实现实际正半定矩阵，应用上述等距拼接到任意有限两个实在复 Hermitian PSD 团块共公共矩阵的情形，严格验证实际全块 PSD、两个精确主子矩阵、提取真实三块结构的跨块矩阵。无需非空公共点、独立、可逆或归一化；公共为空时实际正交直和块对角。习题23.4中的真实三维向量和全部实际内积、未知边 i/4、为任意实际 PSD 补全证明公共两向量相等及真实非零核向量 (1,-1,0,0)，因此真实 determinant 永远为零。

完整来源、SHA-256 与原题解配对及声明、公理见 `SEVENTEENTH_SOURCE_INDEX.jsonl`；局部锚见 `../../source-anchors/book-mathematical-optical-coherence/17-gram-block-gluing.md`。
