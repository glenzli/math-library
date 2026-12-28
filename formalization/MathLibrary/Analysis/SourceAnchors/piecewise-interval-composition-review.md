# 分段单调复合

本批对应《数学分析》第 39 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的习题 39.5 与配答。 [逐对象索引](piecewise-interval-composition-source-index.jsonl)

在递增段应用区间换元，在递减段用自变量反射。相邻区间共用同一个普通导数，将该导数的区间积分拼接后恢复整段函数增量。由此得到一般有限分割的复合结论。正弦例子直接检查四段的单调性，并用指数 \(-1/2\) 的可积性恢复平方根的增量。扩展实数总变差等于 \(4\)，因此通常的实数总变差也等于 \(4\)。

[稳定来源页](36-piecewise-absolute-continuity.md) · [契约](piecewise-interval-composition-contracts.json)

```sh
lake build MathLibrary.Analysis.PiecewiseIntervalComposition.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/piecewise-interval-composition-source-index.jsonl
```
