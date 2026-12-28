# Takagi 级数的实际二进插值

Takagi 函数在每个二进网格上的实际分段线性插值等于该级数的有限前缀。 有限前缀在网格点与函数相等，在每个闭网格单元上仿射。用两端确定仿射函数，含初始层。

[稳定来源页](49-takagi-dyadic-interpolation.md) · [逐对象索引](takagi-dyadic-interpolation-source-index.jsonl) · [契约](takagi-dyadic-interpolation-contracts.json)

```sh
lake build MathLibrary.Analysis.TakagiDyadicInterpolants.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/takagi-dyadic-interpolation-source-index.jsonl
```
