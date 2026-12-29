# 数学光学相干性：第十九批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前十八批与共享入口保持不动。

**2 个完整新增原文对象**：定理23.3及完整配对习题23.2。0 新 partial、0 mathlib-only。

- `SchurInverseQuadratic.lean`：真正两块及三块 Schur 逆矩阵公式，实际最大行列式补全的逆按公共及两侧块全部展开。实际任意完整向量共轭二次型通过分块乘法等于两个团块的真实逆二次型之和减去真实公共项。实际两非公共交叉块为零，逐元素直接检验。
- `SchurInverseExamples.lean`：真实一维公共矩阵与复边i/3、1/2的两团块，A逆为A，P=8/9、Q=3/4，真正正定两块；真实唯一最大边−i/6、完整矩阵正定且 det2/3，非公共二点真实逆元素为零。

完整来源哈希、原题解、声明及公理在 `NINETEENTH_SOURCE_INDEX.jsonl`；局部锚 `../../source-anchors/book-mathematical-optical-coherence/19-schur-inverse-quadratic.md`。
