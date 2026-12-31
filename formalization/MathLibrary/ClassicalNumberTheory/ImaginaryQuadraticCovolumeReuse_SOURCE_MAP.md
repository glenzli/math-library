# 虚二次域理想格余面积的精确 Mathlib 复用
对应[第二十五章公式25.1](../../../books/classical-number-theory/25_imaginary_quadratic_ideal_lattices_and_minkowski_bound.md)、[局部来源索引](../../source-anchors/book-classical-number-theory/imaginary-quadratic-covolume-reuse.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bt-imaginary-quadratic-covolume-reuse.md)。

固定Mathlib mixedEmbedding.covolume_idealLattice 在实际数域混合嵌入、实际理想格上证明余体积与范数、判别式的关系。虚二次域次数2、复处1、实处0，混合空间是空实坐标及唯一复坐标的标准复平面表示。非零整理想转分式理想时绝对范数相容，系数化简为1/2，严格对应原公式。仅登记标准结论精确复用，不增加重复Lean，不宣称教材基变换路线独立完成。原教材83557766cc91383beb8d514e1de88083b5494b33，目标Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。

严格核验：任意次数2复处1的数域，真实实处数0，任意实际非零整理想，经标准分式理想嵌入，实际混合嵌入理想格的ZLattice.covolume（真实volume）严格等于sqrt|discr|/2乘真实Ideal.absNorm。四个标准声明独立#check及#print axioms仅标准公理，固定源锚及源截取通过。未新增重复Lean声明。
