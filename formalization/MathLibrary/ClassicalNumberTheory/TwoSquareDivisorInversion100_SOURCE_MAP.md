# 100平方和除数和与实际平方因子Möbius反演实例
对应[第二十二章配题22.3](../../../books/classical-number-theory/22_two_square_representation_count_and_primitive_points.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十二章)、[Lean模块](TwoSquareDivisorInversion100.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/two-square-divisor-inversion-100.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-two-square-divisor-inversion-100.md)。

实际Nat.divisors 100及奇约数1、5、25，定义真实整数特征χ4并得到除数和3、乘四12恰等于真实平方和有序带符号格点基数。使用已验集合定义与归约视图相等、Nodup后Lean内核计算100、25、4、1的实际全体格点数12、12、4、4与本原0、8、0、4。实际平方整除因子1、2、5、10，精确调用固定Mathlib Möbius函数的单位、素数、互素乘法定理证明权1、−1、−1、1；四个具体前向计数等式及实际平方因子有限反演和12−12−4+4=0与真实本原基数均严格核对。不宣称一般22.1–22.3定理已完成。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，七公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.TwoSquareDivisorInversion100
python3 verify_sources.py --index source-anchors/book-classical-number-theory/two-square-divisor-inversion-100.jsonl
```
