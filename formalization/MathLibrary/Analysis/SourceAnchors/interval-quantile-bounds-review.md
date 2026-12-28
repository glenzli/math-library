# 广义逆夹逼与网格分位

实际广义逆满足概率截取后的双侧夹逼、连续模误差界和正斜率下的 δ/μ 界。 在超水平集的实际下确界处用右连续验证阈值。区别连续严格递增参考函数的真逆和可能跳跃的近似，核对包括概率端点的裁剪及连续模。

地板网格 CDF 的广义逆是 ceil(np)/n，正向与分位误差上确界均为 1/n。 直接识别超水平集并验证两个上确界。实际地板网格右连续，在分割点跳跃。

[稳定来源页](45-interval-quantile-bounds.md) · [逐对象索引](interval-quantile-bounds-source-index.jsonl) · [契约](interval-quantile-bounds-contracts.json)

```sh
lake build MathLibrary.Analysis.IntervalQuantileBounds.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/interval-quantile-bounds-source-index.jsonl
```
