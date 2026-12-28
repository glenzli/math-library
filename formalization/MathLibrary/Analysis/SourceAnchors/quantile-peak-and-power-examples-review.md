# 移动三角峰与裁剪幂分位

移动三角峰逐点趋零，最大误差为一，最初两个正序号在两点的变动方向相反。 用真实绝对值公式证明固定点在大序号时函数精确为零，峰心实际取得一。最初两项按配答取正索引。

裁剪幂分布的正向最大误差为 δ，实际广义逆在两段分别为零和 (p−δ)^(1/k)，最大分位误差为 δ^(1/k)。 验证概率 p=δ 取到最大值，且分位误差与正向误差的比例在 δ 向零时发散。

[稳定来源页](48-quantile-peak-and-power-examples.md) · [逐对象索引](quantile-peak-and-power-examples-source-index.jsonl) · [契约](quantile-peak-and-power-examples-contracts.json)

```sh
lake build MathLibrary.Analysis.QuantilePowerExamples.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/quantile-peak-and-power-examples-source-index.jsonl
```
