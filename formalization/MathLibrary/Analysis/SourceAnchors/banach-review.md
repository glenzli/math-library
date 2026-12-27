# Banach 层数公式、带权换元与平面截线长度

本批核对《数学分析》定理 29.1、推论 29.2 和推论 29.3。源文取自固定 Git 修订 `3d168f1f9c5c91646fef8acdae71728fced63090`。索引记录原文区间、原文件和逐对象的 SHA-256、稳定锚点以及 Lean 声明。 [逐对象索引](banach-source-index.jsonl)

- 定理 29.1 对任意闭区间上的连续实函数成立。证明逐层计实际参数点，允许无穷重数和无穷总变差，另处理单点区间。标量绝对连续部分再识别为绝对导数的积分。
- 推论 29.2 构造截断函数的真实导数和阈值水平集上的零导数，先求所有开带的测度，再推广到任意非负 Borel 权重。
- 推论 29.3 对任意绝对连续平面曲线成立。两坐标的绝对导数之和提供可积控制。联合 Borel 可测性来自真实参数纤维，所有方向共有几乎处处的参数导数。应用带权换元的单位权重情形和 Tonelli，并计算半周投影积分，得到系数 \(1/2\)。

定理 29.1 用到了有限穿越积分 `lintegral_strict_crossings_eq_sum_abs` 和任意细网格长度极限 `MetricCurveGrid.tendsto_polygonalLength_of_mesh_tendsto_zero`。它们来自此前已核对的跨模块锚点。本批的两条推论经私有的截断、投影辅助引理调用对应的前序结果。

在固定 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，16 个模块的指定 Lake 目标、逐文件严格编译及独立导入样例均通过。逐对象重放检查了 37 个不同声明，公理报告仅出现 `propext`、`Classical.choice` 和 `Quot.sound`。 [三项来源契约](banach-contracts.json)

可在 `formalization/` 下执行以下检查。

```sh
lake build MathLibrary.Analysis.Banach.BanachWeightedSubstitution MathLibrary.Analysis.Banach.PlanarCrossingLength
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/banach-source-index.jsonl
```
