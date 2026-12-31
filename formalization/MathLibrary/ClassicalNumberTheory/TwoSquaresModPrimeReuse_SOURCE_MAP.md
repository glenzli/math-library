# 模素数两平方拼合的精确 Mathlib 复用
对应[第二十四章引理24.1](../../../books/classical-number-theory/24_four_square_theorem_via_a_four_dimensional_lattice.md)、[局部来源索引](../../source-anchors/book-classical-number-theory/two-squares-mod-prime-reuse.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bl-two-squares-mod-prime-reuse.md)。

固定Mathlib Nat.sq_add_sq_zmodEq 对任意自然素数p及任意整数右侧提供两个自然数平方的整数模同余见证。代入−1并嵌入整数即完整原命题，且无需限制p为奇素数。只登记精确复用，不重复实现。原教材83557766cc91383beb8d514e1de88083b5494b33，目标Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。

严格核验：临时实际Lean特化中任意自然素数的原整数模同余全结论成立，无新增本地Lean声明；独立#check及#print axioms仅标准公理，固定源锚及源截取检查通过。
