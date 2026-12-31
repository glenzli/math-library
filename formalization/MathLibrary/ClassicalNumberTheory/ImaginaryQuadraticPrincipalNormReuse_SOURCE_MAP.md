# 虚二次域主理想范数与复嵌入模平方
对应[第二十五章公式25.2](../../../books/classical-number-theory/25_imaginary_quadratic_ideal_lattices_and_minkowski_bound.md)、[局部来源索引](../../source-anchors/book-classical-number-theory/imaginary-quadratic-principal-norm-reuse.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bs-imaginary-quadratic-principal-norm-reuse.md)。

固定Mathlib的实际整理想范数与元素范数等式、数域和整数环范数相容、无穷处范数乘积以及次数计数，组合后在次数2、复处1的虚二次域给任意复嵌入α的模平方，严格对应原公式。仅精确复用标准数学结论，不新增重复Lean，也不冒认原复乘法面积证明独立完成。原教材83557766cc91383beb8d514e1de88083b5494b33，目标Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。

严格核验：实际次数2复处1的任意数域、任意复嵌入与实际整数环元素a，临时Lean特化严格证明实际Ideal.absNorm(span{a})等于复嵌入a的模平方。唯一复处及乘数2均由已有次数计数推出；五标准声明独立#check及#print axioms仅标准公理，固定源锚及源截取通过。没有新增重复Lean声明。
