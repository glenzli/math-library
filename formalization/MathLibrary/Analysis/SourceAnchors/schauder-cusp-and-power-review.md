# 折点和端点幂函数的 Schauder 系数

绝对值折点例的仿射首项恒为 1/2，唯一非零帽系数为 −1/2。 真实网格在首层细分后都含折点，用节点顺序证明每个细格均位于同一仿射片。

幂函数左端系数有精确值，Hölder 指数恰为 α，常数一有效。 包含零端点的 Lebesgue 区间积分给上界，真实左端系数与任一更高指数的应有衰减比趋于无穷。

[稳定来源页](51-schauder-cusp-and-power.md) · [逐对象索引](schauder-cusp-and-power-source-index.jsonl) · [契约](schauder-cusp-and-power-contracts.json)

```sh
lake build MathLibrary.Analysis.SchauderCuspAndPower.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/schauder-cusp-and-power-source-index.jsonl
```
