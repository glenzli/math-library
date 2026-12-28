# Cantor 混合函数的逆

本批对应《数学分析》第 38 章习题 38.2 及配答。用 Mathlib 的三分 Cantor 集同胚，把独立公平的三进数字 0、2 送到实线。所得分布无原子，集中于该闭集。它的分布函数连续，在闭集外局部常值。

Stieltjes 测度的线性给出正向增量分解。由正向增量下界得到实际逆的 Lipschitz 界。逆增量密度给出两个区域上的导数和 Cantor 集正向像的长度。原题、配答与所引用例 38.1 的行号和哈希见索引。

[逐对象索引](cantor-mixture-source-index.jsonl) · [稳定来源页](39-cantor-mixture-inverse.md) · [契约](cantor-mixture-contracts.json)

```sh
lake build MathLibrary.Analysis.CantorMixture.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/cantor-mixture-source-index.jsonl
```
