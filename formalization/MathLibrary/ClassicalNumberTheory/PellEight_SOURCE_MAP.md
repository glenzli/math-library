# D=8普通平方范数方程与非平方自由参数

对应[第二十章配题20.5](../../../books/classical-number-theory/20_pell_equations_and_positive_quadratic_units.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十章)、[Lean模块](PellEight.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/pell-eight.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ba-pell-eight.md)。

八非平方且不是平方自由自然数；平方根八无理。真实约化状态(2,4,1),(2,1,4)与第三返回，进一步完整实际部分商流与最小周期二均严格验收。正一(3,1)直接范数验证，并用整数平方比较证明最小；负一由模八整数平方有限余数严格排除。原配答关于平方自由和全整数环并非必要的解释，由固定Mathlib三个现成声明直接给出：Zsqrtd.norm_mul 和 Zsqrtd.norm_eq_one_iff 对任意整数参数的自身环成立，不要求全整数环；Pell.IsFundamental.exists_of_not_isSquare 只要求参数正且非平方，不要求平方自由。这里不重复证明上述一般Mathlib结果，五个本地声明和三个精确复用声明共同对应一个独立完整源配题。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，八公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PellEight
python3 verify_sources.py --index source-anchors/book-classical-number-theory/pell-eight.jsonl
```
