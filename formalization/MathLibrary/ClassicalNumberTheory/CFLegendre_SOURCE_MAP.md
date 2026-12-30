# Legendre逼近判据的精确Mathlib复用

对应[第二十章引理20.2](../../../books/classical-number-theory/20_pell_equations_and_positive_quadratic_units.md)、[局部来源索引](../../source-anchors/book-classical-number-theory/cf-legendre.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-aw-cf-legendre.md)。

固定 Mathlib Real.exists_convs_eq_rat，模块 Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions。直接表达源的严格不等式与真实 GenContFract.of 的渐近分数；已约分有理数在 Mathlib 由正分母 Rat.den 唯一表示，原题的既约和正分母前提恰对应定义。Mathlib 定理更强，不要求输入无理。复用该定理，不新增重复的定理包装或展开证明。

固定教材83557766cc91383beb8d514e1de88083b5494b33；Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。
