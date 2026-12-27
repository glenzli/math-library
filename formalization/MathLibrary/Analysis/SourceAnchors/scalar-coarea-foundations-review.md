# 零测切片与标量余面积练习

对应《数学分析》固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的引理 31.1 及习题 31.1、31.3、31.4。 [原文、配答、稳定锚点与证明](scalar-coarea-foundations-source-index.jsonl)

- 真实细 Hausdorff 覆盖给出可测主控，证明 Lebesgue 零测集和实际零梯度可微点集的切片几乎处处零测，覆盖一维源域。
- 线性高度的真实法向坐标给出加权余面积和位移读数。双曲线图形用已核对的带权面积公式，得到高度函数在 $0<t\le1$ 时为 1，在 $1<t<2$ 时为 $2-t$，其他高度为 0。平台的零高度切片保留无穷面积。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，四个模块的 Lake 构建、严格编译与独立导入均通过。来源入口重放 4 条记录、3 对题答和 82 个声明的公理报告。 [四项稳定契约](scalar-coarea-foundations-contracts.json)

```sh
lake build MathLibrary.Analysis.Coarea.ScalarSliceMajorant MathLibrary.Analysis.Coarea.LinearScalarCoarea MathLibrary.Analysis.Coarea.ProductLevelCoarea MathLibrary.Analysis.Coarea.PositivePartCoarea
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/scalar-coarea-foundations-source-index.jsonl
```
