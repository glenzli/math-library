# 指数常数 e 的阶乘尾与无理性

本批对应 [第十七章17.2定理和配题17.1](../../../books/classical-number-theory/17_irrationality_of_e_and_pi_squared_by_small_integers.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十七章)，[Lean模块](EulerFactorialTail.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/euler-factorial-tail.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-y-euler-factorial-tail.md)。

使用真实 Real.exp 1 的指数级数及阶乘整除、连续因子精确乘积。有限前缀乘 n! 后为整数，剩余量等于真实阶乘比无穷和；首项和额外正项给严格下界，标准阶乘幂界和第二项严格不等式给严格几何级数上界。若指数常数有理，令 n 为整数分母绝对值，n! 清除分母，剩余量成为严格介于零和一的整数，矛盾。配题严格未缩放上下界及等价上界由此获得，再夹逼得到真实归一余项的极限1。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，当前原文、配答字节一致；本地主线62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6 单模块严格编译，十个公开声明公理复验均仅允许标准公理子集；两个完整对象，定理一、配题一，无部分项。未修改公共入口、未做全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.EulerFactorialTail
python3 verify_sources.py --index source-anchors/book-classical-number-theory/euler-factorial-tail.jsonl
```
