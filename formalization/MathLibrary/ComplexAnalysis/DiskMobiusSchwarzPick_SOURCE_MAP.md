# 《复分析》圆盘 Möbius 自同构与 Schwarz–Pick

教材修订 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 的[第十章](../../../books/complex-analysis/10_open_mapping_and_schwarz_pick.md) 第78–107、109–115行，与当前工作树这两个区间逐字节一致。来源、逐声明传递公理见[独立索引](../../source-anchors/book-complex-analysis/mobius-and-schwarz-pick.jsonl)，稳定标识见[锚文稿](../../source-anchors/book-complex-analysis/appendix-c-mobius-and-schwarz-pick.md)。

- 定理10.7：构造真实分式、自同构及导数，验证真实规范化复合，证明模长和导数不等式、等号刚性及逆向处处等号。
- 推论10.8：通过实际逆像与固定零点的 Schwarz 刚性得到分类，反向实际构造双全纯复合。 
- 第78–93行未独立编号的 Möbius 构造作为定理10.7的支撑与辅助锚，不额外计数。

固定 Lean 4.29.1 / Mathlib 5e932f97：

```sh
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.DiskMobiusSchwarzPick
python3 verify_sources.py --index source-anchors/book-complex-analysis/mobius-and-schwarz-pick.jsonl
```
