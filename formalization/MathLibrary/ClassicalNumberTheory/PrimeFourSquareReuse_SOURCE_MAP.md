# 素数四平方表示的精确 Mathlib 复用
对应[第二十四章定理24.2](../../../books/classical-number-theory/24_four_square_theorem_via_a_four_dimensional_lattice.md)、[局部来源索引](../../source-anchors/book-classical-number-theory/prime-four-square-reuse.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bj-prime-four-square-reuse.md)。

固定 Mathlib 的 Nat.Prime.sum_four_squares 为任意自然素数给出四个自然数平方和；四个见证嵌入整数即教材原定理。仅精确复用原结论，不增加重复证明，不宣称原几何数论证明中的实际四维格、体积及格点步骤已完成。原教材83557766cc91383beb8d514e1de88083b5494b33，目标Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。

严格核验：临时实际Lean特化证明对自然素数p的整数四平方表示全部成立，无新增本地Lean声明；独立#check及#print axioms仅标准公理，固定源锚及源截取检查通过。
