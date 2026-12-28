# 四分之三奇异质量的单调逆

本批对应《数学分析》第 38 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的习题 38.3 与配答。例 38.4 原文第 56–63 行给出闭集、空内部与指定长度条件，段落 SHA-256 为 `bf3346c8ea88276bbe0716125ca87eecb9ae06eeafba5c392192ef692bd8cf5d`。 [逐对象索引](prescribed-mass-inverse-source-index.jsonl)

由真实指标积分得到严格递增原函数，并构造它在单位区间上的连续逆。正向导数在闭集上几乎处处为零，在补集上为四；逆导数在像区间上几乎处处为四分之一。闭集的像具有零 Lebesgue 长度，真实逆增量测度在同一集合上取四分之三，且其规范奇异部分恰好全由该集合承载。

[稳定来源页](38-prescribed-mass-inverse.md) · [契约](prescribed-mass-inverse-contracts.json)

```sh
lake build MathLibrary.Analysis.PrescribedMassInverse.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/prescribed-mass-inverse-source-index.jsonl
```
