# Takagi 插值的真实平方导数积分

实际二进插值普通导数的平方 Lebesgue 积分恰为 n。插值一致趋于 Takagi，平方积分趋向无穷。 几乎处处导数是真格斜率，有限格的真实 Lebesgue 积分等于斜率平方和乘格宽。父子斜率差一正一负，给出等宽平方和递推。

[稳定来源页](54-takagi-dyadic-slope-energy.md) · [逐对象索引](takagi-dyadic-slope-energy-source-index.jsonl) · [契约](takagi-dyadic-slope-energy-contracts.json)

```sh
lake build MathLibrary.Analysis.TakagiSlopeEnergy.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/takagi-dyadic-slope-energy-source-index.jsonl
```
