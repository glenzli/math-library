# Takagi 在三分之一处的交替斜率

实际含 1/3 的二进插值区间斜率在偶数层为零、奇数层为一，Takagi 函数在该点不可导。 真实插值左右子格斜率比父格分别增加一与减少一。两端夹逼割线若存在有限导数必须收敛，交替值排除。

[稳定来源页](50-takagi-third-dyadic-slopes.md) · [逐对象索引](takagi-third-dyadic-slopes-source-index.jsonl) · [契约](takagi-third-dyadic-slopes-contracts.json)

```sh
lake build MathLibrary.Analysis.TakagiThirdSlopes.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/takagi-third-dyadic-slopes-source-index.jsonl
```
