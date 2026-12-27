# 区间增量测度与胖 Cantor 集

本批对应《数学分析》第 38 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的 §38.1 第 5–20 行和习题 38.5。 [逐对象索引](monotone-interval-measure-source-index.jsonl)

利用实际闭区间同胚的逆将目标 Lebesgue 测度推成源区间的增量测度。对 Borel 集，测度等于其像的长度。半开区间的测度等于相应端点的函数增量。几乎处处的普通导数通过一维换元给出 Radon–Nikodym 密度，奇异部分由零集承载。总质量与导数积分的比较给出绝对连续、奇异部分为零、保 Borel 零集的等价关系。

实际闭区间树给出各层长度的有限乘积及其极限。极限闭集无内点，Lebesgue 测度为二分之一。指示积分得到真正的连续严格递增同胚。极限集的像为零测，逆增量测度在该像上的质量及其 Lebesgue 奇异部分的总质量均为二分之一。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，11 个模块通过严格编译，包含 Replay 入口。来源重放核对 2 条记录、1 个题答对、63 条公开声明的公理报告。 [稳定来源页](33-monotone-interval-measure-and-fat-cantor.md) · [契约](monotone-interval-measure-contracts.json)

```sh
lake build MathLibrary.Analysis.MonotoneInverseMeasure.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/monotone-interval-measure-source-index.jsonl
```
