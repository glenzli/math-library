# Takagi 级数的数值和差商

真实 Takagi 级数在 1/4、3/8、1/5 处的值依次是 1/2、5/8、8/15。 核对波形恰等于到整数格的距离。前两点的尾项为零，1/5 的距离以两步周期交替，按等比级数求出真实和。

沿 2⁻ⁿ 步长的左右增量均为 (n−2)2⁻ⁿ，左差商趋向负无穷，右差商趋向正无穷。 先计算真实二进点值和对称性，再核对普通左右差商及各自数列极限。

[稳定来源页](41-takagi-exact-examples.md) · [逐对象索引](takagi-examples-source-index.jsonl) · [契约](takagi-examples-contracts.json)

```sh
lake build MathLibrary.Analysis.TakagiExamples.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/takagi-examples-source-index.jsonl
```
