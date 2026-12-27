# 一般 Lipschitz 面积公式

本批核对《数学分析》定理 30.3 无权与带权两部分。来源是固定 Git 修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的第 51–68 行。 [逐对象索引](lipschitz-area-formula-source-index.jsonl)

定理适用于正维欧氏源空间、任意欧氏目标、开域上的 Lipschitz 映射及任意 Borel 参数集。模型采用实际 Fréchet 导数的 Gram 因子、标准 Lebesgue 测度和归一化 Hausdorff 测度。非负 Borel 权重可定义在全空间，也可只定义在参数集上。纤维和使用扩展非负值并保留无限原像。

证明先移除不可微点与秩亏点的零测像。满秩部分用可数 Borel 单射片，Lusin–Souslin 给像可测性，实际原像与命中分片建立双射。相对误差控制像测度与雅可比积分，令误差趋零。带权版将各 Borel 截片的实际计数表示为纤维计数测度，以单调逼近重放任意非负 Borel 权重。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，五个模块通过 Lake 构建和严格编译，三个入口经稳定来源契约核对。独立导入验证覆盖二维图映射到三维和一维参数集上的 Borel 权重。来源索引重放 16 个公开声明与原文哈希。 [稳定契约](lipschitz-area-formula-contracts.json)

本定理与此前两条面积关系、两项引理和五道题的逐对象核对合计对应该章明确列出的十个对象。

```sh
lake build MathLibrary.Analysis.AreaFormula.LipschitzAreaFormula
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/lipschitz-area-formula-source-index.jsonl
```
