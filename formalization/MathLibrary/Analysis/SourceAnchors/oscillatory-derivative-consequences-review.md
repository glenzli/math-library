# 稠密导数间断的两个应用

实际 F=4x+f 在闭区间严格递增，普通导数仍恰在有理内点不连续，并且没有任一单调方向。 具体几何系数和为一。MVT 转换导数下界，导数加四保留连续性，Darboux 性质排除单调时的跳跃。

任一非退化内部闭段，大序号的真实向前差商全部有定义，逐点趋向普通导数且不存在一致极限。 核对偏移留在原定义域；差商连续，加上真实导数点态极限，一致极限会使闭段内部的有理点导数连续。

[稳定来源页](56-oscillatory-derivative-consequences.md) · [逐对象索引](oscillatory-derivative-consequences-source-index.jsonl) · [契约](oscillatory-derivative-consequences-contracts.json)

```sh
lake build MathLibrary.Analysis.OscillatoryDerivativeConsequences.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/oscillatory-derivative-consequences-source-index.jsonl
```
