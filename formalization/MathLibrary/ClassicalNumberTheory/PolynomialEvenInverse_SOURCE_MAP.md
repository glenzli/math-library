# 多项式偶阶导数逆与正弦积分

本批对应 [第十七章配题17.4](../../../books/classical-number-theory/17_irrationality_of_e_and_pi_squared_by_small_integers.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十七章)，[Lean模块](PolynomialEvenInverse.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/polynomial-even-inverse.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-aa-polynomial-even-inverse.md)。

以实际实系数多项式定义交错偶阶导数有限和，证明显式逐项抵消恒等式（包含最后剩余导数），令截断次数等于多项式自然次数的一半即可消除末项。非零多项式的二阶导数次数严格低于原次数，因此齐次方程仅有零多项式解，并得到真实多项式唯一解，而非所有实函数解唯一。明确给出零多项式及 P=x² 的实例，证明实际实函数 F' sin−F cos 的导数等于 P sin、连续可积且端点只保留 F，最终真实积分为 π²−4。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，当前原文及配答字节一致；本地主线62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6 单模块严格编译，八个公开声明独立公理复验均仅允许标准公理子集。一个完整配题对象，无部分项。未修改公共入口、未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PolynomialEvenInverse
python3 verify_sources.py --index source-anchors/book-classical-number-theory/polynomial-even-inverse.jsonl
```
