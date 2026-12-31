# 325真实平方和全部格点、本原格点与非负有序解
对应[第二十二章配题22.1](../../../books/classical-number-theory/22_two_square_representation_count_and_primitive_points.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十二章)、[Lean模块](TwoSquareCount325.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/two-square-count-325.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-two-square-count-325.md)。

定义真实有序带符号整数格点集合及本原集合，并分别证明对任意自然n、任意整数坐标的精确成员充要条件；自然平方根界保证无截断遗漏。使用可计算有界列表，严格核验325的全体24点、本原16点及因数分解，列表无重复且真实Finset基数等于长度。全部非负有序解恰为(1,18)、(6,17)、(10,15)，实际坐标最大公因子依次1、1、5。使用Lean内核decide，不用native_decide，不把尚未证明的一般计数公式当作条件。固定教材83557766cc91383beb8d514e1de88083b5494b33与原文、配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，六公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.TwoSquareCount325
python3 verify_sources.py --index source-anchors/book-classical-number-theory/two-square-count-325.jsonl
```
