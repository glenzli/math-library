# 四平方乘法恒等式的精确 Mathlib 复用
对应[第二十四章引理24.3](../../../books/classical-number-theory/24_four_square_theorem_via_a_four_dimensional_lattice.md)、[局部来源索引](../../source-anchors/book-classical-number-theory/euler-four-square-reuse.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bk-euler-four-square-reuse.md)。

固定Mathlib的 euler_four_squares 四个显式双线性式逐项与教材M(a)b相同，仅交换加法项顺序。该恒等式在实数上给出原公式，在整数环上给出原四平方乘法闭合性，故只登记精确复用，不增加重复证明。原教材83557766cc91383beb8d514e1de88083b5494b33，目标Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。

严格核验：临时实际Lean特化中精确实数一般恒等式及四整数平方乘法闭合均成立，无新增本地Lean声明；独立#check及#print axioms仅标准公理，固定源锚及源截取检查通过。
