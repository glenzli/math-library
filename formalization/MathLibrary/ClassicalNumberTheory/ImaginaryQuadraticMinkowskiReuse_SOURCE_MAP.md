# 虚二次域理想类 Minkowski 范数界的精确 Mathlib 复用
对应[第二十五章定理25.2](../../../books/classical-number-theory/25_imaginary_quadratic_ideal_lattices_and_minkowski_bound.md)、[局部来源索引](../../source-anchors/book-classical-number-theory/imaginary-quadratic-minkowski-reuse.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-br-imaginary-quadratic-minkowski-reuse.md)。

固定 Mathlib NumberField.exists_ideal_in_class_of_norm_le 对实际数域整数环类群任意类，给非零整理想代表、同一类的等式和绝对范数的一般Minkowski界。虚二次域次数2、复处数1，系数(4/π)^1·2!/2²精确化简为2/π；整数环判别式为实际NumberField.discr，绝对范数为实际Ideal.absNorm。只登记精确复用，不增加重复Lean，不宣称教材二维圆盘法的中间几何对象已经单独完成。原教材83557766cc91383beb8d514e1de88083b5494b33，目标Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。

严格核验：实际次数2复处数1的任意数域、任意实际类群元素，存在同类非零整理想及实际absNorm≤2√|discr|/π的完整结论，经临时Lean特化严格通过；独立#check及#print axioms仅标准公理，固定源锚及源截取通过。没有新增重复Lean声明。
