# 二进插值的临界连续模

原 §40.3 的真实临界模满足原常数的对数上界；实际 Takagi 的中点系数属于同一类，并排除统一线性界。 按原二进尺度分粗细层，核对 h=1 和 A=0。使用既有 Takagi 模界和实际中点系数恢复验证对数阶尖锐性。

[稳定来源页](59-schauder-logarithmic-endpoint.md) · [逐对象索引](schauder-logarithmic-endpoint-source-index.jsonl) · [契约](schauder-logarithmic-endpoint-contracts.json)

```sh
lake build MathLibrary.Analysis.SchauderLogEndpoint.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/schauder-logarithmic-endpoint-source-index.jsonl
```
