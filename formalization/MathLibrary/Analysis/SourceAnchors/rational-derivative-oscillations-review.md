# 导数恰在有理点不连续

原几何权振荡和在单位区间连续，在内部可微，普通导数恰在其中的有理点处不连续。 实际无重复枚举所有内部有理点，验证函数与导数项两级数一致收敛。无理点所有项连续，有理点去一项的实际尾和连续，两列真实导数极限相差两倍系数。

[稳定来源页](52-rational-derivative-oscillations.md) · [逐对象索引](rational-derivative-oscillations-source-index.jsonl) · [契约](rational-derivative-oscillations-contracts.json)

```sh
lake build MathLibrary.Analysis.RationalDerivativeOscillations.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/rational-derivative-oscillations-source-index.jsonl
```
