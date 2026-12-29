# 数学光学相干性：第十八批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前十七批与共享入口保持不动。

**3 个完整新增原文对象**：定理23.2；习题23.1、23.3及各自完整题解。0 新 partial、0 mathlib-only。

- `PSDDeterminantOrder.lean`：真实有限复 Hermitian 正定矩阵的主子矩阵、半正定非零行列式即正定；真实 PSD 矩阵行列式与本征值乘积、半正定序下归一化谱界及取等条件；实际非奇异谱因子的合同使真实 determinant 单调且唯一取等；真正正定二次型矩阵零 iff 跨块为零。
- `SchurMaximumCompletion.lean`：实际两团块正定时，真实 Schur 补与正定性、实际三块矩阵再次 Schur 化及乘法行列式；实际中心 $F=B^*A^{-1}C$ 的补全正定和真实行列式乘除公式，对所有 PSD 竞争者的全局最大及唯一性。处理奇异竞争补全，允许空指标。具体四点例实际 A 的逆、两个 Schur 余项、−1/6 中心、1/3 最大 det。第二具体例实际 F=0、H=1/6、消公共后两本征值恰 5/6 和 1/2（真实非零向量特征方程双向证明）、实际完整 PD 与 det=5/16、差 1/48。

完整来源、SHA-256、配对题解与声明、公理见 `EIGHTEENTH_SOURCE_INDEX.jsonl`；局部锚 `../../source-anchors/book-mathematical-optical-coherence/18-schur-max-determinant.md`。
