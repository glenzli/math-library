# 数学光学相干性：第十六批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前十五批及共享入口不变。纯抽象复 Hermitian 矩阵、复数 argument 与概率实现，不涉及设备、实际测量或配置。

**9 个完整新增原文对象**：定理21.1、式21.2、推论21.2、例21.3、习题21.1–21.5（5 个完整配对题解）；0 新 partial、0 direct reuse。

- `TrianglePSD.lean` 定义真实三阶 Hermitian 矩阵并验证实际可逆合同因子与残余；真实 PSD 对角与行列式必要性、正主元第二次可逆合同对角化与零主元退化；证明圆盘精确充要、实际 PosDef、边界和退化真实秩、行列式两种确切表达、真实概率实现和单位二阶能量。
- `TrianglePSDExamples.lean` 证明实际复积 argument 的锐阈值及主值全弧，构造实际复数实现所有可行角；明确处理 `Complex.arg` 的 (-π,π] 规范与模2π 下闭区间另一端点。实际各类圆盘边界、数值实/纯虚例、五道原题与原解逐一精确对应。第四题进一步真实核向量和平方可积随机变量线性组合，非形式系数替代。
- 用前批的真实有限概率实现，保留原模块不改；本次隔离验收将原 `FiniteModes.lean` 只作为既有依赖纳入，增加的既有锚不算新增对象。

完整来源行区间、哈希、原解配对、真实声明公理清单见 `SIXTEENTH_SOURCE_INDEX.jsonl`；局部稳定锚见 `../../source-anchors/book-mathematical-optical-coherence/16-triangle-psd-disk.md`。
