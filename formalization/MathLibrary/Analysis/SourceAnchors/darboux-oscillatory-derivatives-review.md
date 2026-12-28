# Darboux 性质与振荡导数

导数的两个严格中间值方向直接对应 Mathlib。 把开区间上的普通导数限制到闭区间，得到既有定理需要的区间导数。见证在开区间内，两个端点值次序都有直接声明。

端点导数界迫使导数取遍 (−1,2)，原题的两段阶跃不可能是导数。 直接消费 Mathlib 的 Darboux 声明，再用原阶跃在两端的实际值和不取零证明矛盾。

振荡函数在零的导数为零，两列原题正点趋零且导数值分别为 1 和 −1。 在零用真实差商的夹逼，在非零点计算普通导数。两列正点之间导数连续，且取得所有中间值。

[稳定来源页](47-darboux-oscillatory-derivatives.md) · [逐对象索引](darboux-oscillatory-derivatives-source-index.jsonl) · [契约](darboux-oscillatory-derivatives-contracts.json)

```sh
lake build MathLibrary.Analysis.DarbouxOscillation.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/darboux-oscillatory-derivatives-source-index.jsonl
```
