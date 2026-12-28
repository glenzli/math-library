# 无穷尖峰的幂复合

本批对应《数学分析》第 39 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的习题 39.3 与配答。例 39.3 第 67–69 行给出三角峰的实际形状，原文 SHA-256 为 `e46019eb5ae3f600e20d440b4aedbe2dd6feb986502e74c47e361a1525a4c546`。 [逐对象索引](dyadic-powered-peaks-source-index.jsonl)

正式模型的索引从零开始，因此第 \(n\) 项对应教材从一开始的第 \(n+1\) 峰。每峰为相应闭区间内的三角函数，峰外为零，点态至多有一峰有贡献。取 \(\alpha\) 次幂以后，每个峰高为 \((n+1)^{-p\alpha}\)。

有限分割包含每个峰的两个端点与中点，因此绝对连续性迫使峰高度可求和。反过来，每个半峰具有可积的普通导数，每峰的绝对导数积分为两倍峰高。峰高可求和时，导数级数在 \(L^1\) 中可求和，复合增量由其积分给出。这证明绝对连续性恰成立于 \(p\alpha>1\)。

[稳定来源页](37-powered-dyadic-peaks.md) · [契约](dyadic-powered-peaks-contracts.json)

```sh
lake build MathLibrary.Analysis.DyadicPoweredPeaks.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/dyadic-powered-peaks-source-index.jsonl
```
