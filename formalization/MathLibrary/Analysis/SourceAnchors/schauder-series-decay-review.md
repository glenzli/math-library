# 交替与几何三角帽级数

交替中点系数按层可和，定义连续函数并恢复所给系数。每个正 Hölder 指数均被排除。 比较多项式衰减的实际层最大系数与任意正指数的几何衰减。实际函数由三角帽级数得到，原中点系数从该函数恢复。

几何系数的全区间尾界为 Arⁿ/(1−r)。1/3 处的实际尾项为 2Arⁿ/[3(1−r)]，其几何衰减阶无法统一改快。 由 2ʲ 对 3 的余数计算实际帽高 2/3，求出尾的真实级数，再排除小于 r 的任意几何率。

[稳定来源页](46-schauder-series-decay-examples.md) · [逐对象索引](schauder-series-decay-source-index.jsonl) · [契约](schauder-series-decay-contracts.json)

```sh
lake build MathLibrary.Analysis.SchauderSeriesExamples.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/schauder-series-decay-source-index.jsonl
```
