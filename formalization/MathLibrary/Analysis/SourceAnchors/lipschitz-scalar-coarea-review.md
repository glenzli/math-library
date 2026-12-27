# 一般标量余面积、球面积与高度密度

本批对应《数学分析》固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的引理 31.2、定理 31.3 和习题 31.2、31.5。 [逐对象索引](lipschitz-scalar-coarea-source-index.jsonl)

引理 31.2 的实际高度坐标图覆盖整个正则集。各片 Borel，逆图由缺失坐标的 Lipschitz 延拓给出。密度点逆导数、保体积坐标插入和 Fubini 给出每层几乎处处的 Gram 与梯度因子。

定理 31.3 用已核验的满维换元和低维面积公式处理单图，沿不交图求和。不可微与零梯度点在源积分中为零，其规范切片在几乎所有高度为零测。结论包含非负扩展权重、完备化下的可测性、一维源域的零维切片，以及仅定义在开域上的权重接口。

球面例调用一般余面积并用同位缩放得到所有正半径的精确面积。密度例证明实际推前的密度等式，平台反例在零高度有质量一的原子。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，14 个模块通过 Lake 构建与严格编译，独立导入通过。来源入口重放 4 条来源记录、2 对配答及 92 个公开声明的公理报告。 [四项稳定契约](lipschitz-scalar-coarea-contracts.json)

与前批合计，本章三个编号引理或定理和五道习题均已有逐对象对应。

```sh
lake build MathLibrary.Analysis.CoareaFormula.LipschitzScalarCoarea MathLibrary.Analysis.CoareaFormula.EuclideanSphereArea MathLibrary.Analysis.CoareaFormula.ScalarRegularHeightDensityFromCoarea
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/lipschitz-scalar-coarea-source-index.jsonl
```
