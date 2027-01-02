# 第43章练习43.2：真实特征标元组递推及原二参数计数

[题面](../../../books/classical-number-theory/43_diagonal_projective_hypersurface_counts_and_character_tuples.md) 85–89 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 2228–2240 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原题及原配答结论完整对应：对实际有限乘法群的全部非单位元有序元组与实际积为一子集计数，实际合法前缀由总积非一刻画，末项唯一为逆积；snoc 与 init 互逆给出真实基数关系 B_{r+1}+B_r=(m−1)^r，从而严格导出原递推。实际 B₁=0，B₂=m−1，B₃=(m−1)(m−2)，B₄=(m−1)(m²−3m+3)，最后一个多项式在整数中表达，以避免自然数中间减法截断。真实乘法特征标的 m 次幂核是原指标群；由既有严格的复值特征标与域单位群同构及 Mathlib 原生循环群幂核基数公式，在 m|q−1 条件下其真实基数恰 m。三元组与原二参数条件（两个均非平凡且乘积非平凡）由真实前缀与二元函数等价对应；子群二元索引与全部原生乘法特征标上原五重约束的实际子集经强制转换双射，因此 B₃ 正是前文 Fermat 曲线的真实修正项数。仅登记练习43.2，不声称一般高维射影点数、Jacobi 或 zeta 提升公式。

[既有真实复值特征标群同构](QuarticFermatJacobiNumerator.lean)。

[来源索引](../../source-anchors/book-classical-number-theory/diagonal-character-tuples.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-ex-diagonal-character-tuples.md)。
