# Hausdorff 面积、降秩与重数练习

本批对应《数学分析》固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的式 (30.1)、式 (30.2)、引理 30.1、引理 30.2 和五道练习。 [来源区间、题答、稳定锚点及声明](area-foundations-source-index.jsonl)

- 两个公式给出归一化 Hausdorff 测度的 Lipschitz 像界和任意欧氏线性映射的实际 Gram 面积因子。
- 降秩像引理覆盖正余维。近线性引理给出覆盖整个满秩可微集的可数 Borel 不交片，并控制每点的实际导数误差。
- 五题分别核验斜面、折叠、压缩、圆柱侧面与双 Lipschitz 逆映射。在压缩底边保留无穷纤维，在圆柱接缝保留一个原像。

固定 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，10 个模块的 Lake 构建、严格编译与独立导入均通过。正常索引入口重放了 9 条来源记录、5 对题答和 114 个声明的公理报告。 [九项稳定契约](area-foundations-contracts.json)

```sh
lake build MathLibrary.Analysis.Area.NearLinearBorelPartition MathLibrary.Analysis.Area.CylinderHausdorffArea MathLibrary.Analysis.Area.BiLipschitzDerivativeInverse
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/area-foundations-source-index.jsonl
```
