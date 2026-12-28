# Takagi 的单侧发散与处处不可微

原 §41.4 的实际两侧增量下界为 (n−2m)2⁻ⁿ；右、左差商沿对应步长发散，端点保留合法一侧。结合上一节得闭区间处处无有限域内导数。 用几何缩放精确求后段增量，统一 Lipschitz 界控制前 m 项。对合法采样验证两类滤子极限，成品同时消费非二进内点结果。

[稳定来源页](58-takagi-dyadic-endpoint-slopes.md) · [逐对象索引](takagi-dyadic-endpoint-slopes-source-index.jsonl) · [契约](takagi-dyadic-endpoint-slopes-contracts.json)

```sh
lake build MathLibrary.Analysis.TakagiDyadicEndpoints.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/takagi-dyadic-endpoint-slopes-source-index.jsonl
```
