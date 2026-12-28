# Takagi 非二进点的实际割线

原 §41.3 的实际二进割线相邻项差的绝对值恒为一，任何非二进内点的普通有限导数均不存在。 先核实际开格存在唯一且其后代为左右子格。两端距离被格宽控制，有限导数会迫使实际双端割线收敛。

[稳定来源页](57-takagi-nondyadic-secants.md) · [逐对象索引](takagi-nondyadic-secants-source-index.jsonl) · [契约](takagi-nondyadic-secants-contracts.json)

```sh
lake build MathLibrary.Analysis.TakagiNondyadicSecants.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/takagi-nondyadic-secants-source-index.jsonl
```
