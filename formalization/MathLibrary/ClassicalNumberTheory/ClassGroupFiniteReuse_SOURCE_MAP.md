# 数域理想类群有限性的精确 Mathlib 复用
对应[第二十五章推论25.3](../../../books/classical-number-theory/25_imaginary_quadratic_ideal_lattices_and_minkowski_bound.md)、[局部来源索引](../../source-anchors/book-classical-number-theory/class-group-finite-reuse.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bq-class-group-finite-reuse.md)。

固定Mathlib NumberField.RingOfIntegers.instFintypeClassGroup 对任意数域K的真实整数环𝓞 K的理想类群提供Fintype实例，推出虚二次域的同一理想类群有限。不重复实现，不冒认原证明中的固定指数理想枚举路径单独完成。原教材83557766cc91383beb8d514e1de88083b5494b33，目标Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。

严格核验：实际任意数域K的整数环类群的Finite类型综合通过；独立#check及#print axioms仅标准公理、固定源锚及源截取验证通过，无新增重复Lean声明。
