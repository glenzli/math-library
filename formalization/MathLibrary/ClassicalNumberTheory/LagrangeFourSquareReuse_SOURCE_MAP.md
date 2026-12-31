# Lagrange 四平方定理的精确 Mathlib 复用
对应[第二十四章定理24.4](../../../books/classical-number-theory/24_four_square_theorem_via_a_four_dimensional_lattice.md)、[局部来源索引](../../source-anchors/book-classical-number-theory/lagrange-four-square-reuse.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bi-lagrange-four-square-reuse.md)。

固定 Mathlib 的 Nat.sum_four_squares 为任意自然数给出四个自然数平方和。非负整数经 toNat 转换后，四个自然数见证嵌入整数便得到教材原定理。仅登记原结论的精确复用，不增加重复证明，不宣称原教材几何数论途径已经完成。原文定理及证明固定83557766cc91383beb8d514e1de88083b5494b33，目标Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。

严格核验：临时实际Lean特化证明对任意整数n≥0的原命题全部成立，无新增本地Lean声明；独立#check及#print axioms仅标准公理，固定源锚及源截取检查通过。
