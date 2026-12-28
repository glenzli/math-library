# Takagi 临界连续模

实际 Takagi 连续模满足临界对数上下界，函数不满足 Lipschitz 条件，且满足每个 0<α<1 的 Hölder 界。 上界来自前项斜率及尾幅。下界由实际二进节点的函数值推出，连续模是真实差值上确界。

教材常数 2+1/[e(1−α)log 2] 在 0<h≤1 有效，α=1 时没有线性常数。 小尺度用真实模界和指数最大值，大尺度由函数值在单位区间内控制。在线性边界用真实二进点增量排除统一常数。

[稳定来源页](43-takagi-critical-modulus.md) · [逐对象索引](takagi-critical-modulus-source-index.jsonl) · [契约](takagi-critical-modulus-contracts.json)

```sh
lake build MathLibrary.Analysis.TakagiCriticalModulus.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/takagi-critical-modulus-source-index.jsonl
```
