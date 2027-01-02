# 第43章练习43.3：两种真实对角射影二次曲面的点数

[题面](../../../books/classical-number-theory/43_diagonal_projective_hypersurface_counts_and_character_tuples.md) 91–95 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 2242–2246 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原题及原配答结论完整对应：实际奇素数域中的四坐标齐次方程 x²+y²+z²+dw²=0 的全体真实解（含零向量）；实际非零齐次解空间由非零域单位按真实四坐标缩放自由作用，稳定子平凡，原生轨道商乘单位群精确恢复全部非零解，故实际射影点数乘(p−1)等于真实齐次解数减一。原生二次 Gauss 和由精确平方公式得四次幂 p²、除以 p 得 p。原生四坐标加法和按真实域的乘积严格因子化，既有实际二次平方和公式及非零字符符号给出每个非零外层系数贡献 χ₂(d)p²，零外层系数贡献 p⁴；加法正交性逐点给出原方程的真实指示函数。由此独立计算实际齐次解数，再用真实自由商恢复射影点数 1+p+p²+pχ₂(d)。所有系数一给 (p+1)²，末系数为非平方给 p²+1。配答中 m=2 时 B₄=1 的唯一修正元组来自此前已独立形式化的真实特征标元组基数定理 diagonalTuple_ex43_2（奇素数 p 有 2|p−1，代入 m=2），在本题仅引用其既有出处，不重复导入或计数。此处对原四元二次方程直接证明，不假定一般高维计数或提升公式。仅登记原题练习43.3。

[真实二次 Gauss 完全和](GaussCompletionCases.lean)；[既有原生特征标元组基数](DiagonalCharacterTupleCounts.lean)（原题中的唯一修正元组出处）。

[来源索引](../../source-anchors/book-classical-number-theory/diagonal-projective-quadric.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-ex-diagonal-projective-quadric.md)。
