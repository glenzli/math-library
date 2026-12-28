# 平坦换元与绝对值复合习题

本批对应《数学分析》第 39 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的习题 39.2、39.4 与配答。 [逐对象索引](monotone-composition-exercises-source-index.jsonl)

习题 39.2 使用普通导数和第 39.1 节实际区间换元。两个指标函数对应的普通前像长度为 \(1/2\) 与 \(2/3\)，带权积分与目标积分分别为 \(0\) 与 \(1/3\)。习题 39.4 证明 \(|x^3-x|\) 在 \([-2,2]\) 上绝对连续。非根处给出普通链式导数，根处通过可微局部逆推出不可导，覆盖三个内点。

[稳定来源页](35-monotone-substitution-exercises.md) · [契约](monotone-composition-exercises-contracts.json)

```sh
lake build MathLibrary.Analysis.MonotoneCompositionExamples.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/monotone-composition-exercises-source-index.jsonl
```
