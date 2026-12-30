# 指数常数的有理逼近界与倒数整数指数

本批对应 [第十七章配题17.2、17.5](../../../books/classical-number-theory/17_irrationality_of_e_and_pi_squared_by_small_integers.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十七章)，[Lean模块](EulerRationalExercises.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/euler-rational-exercises.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-z-euler-rational-exercises.md)。

基于实际整数与实数距离，证明小数部分严格介于0和1/2时，整数部分离所有整数最近，且相邻两整数距离分别为该小数部分和其补数；3/4 给出若省略半界则失败的真实反例。然后用前批真实指数级数正尾界、阶乘整除清除任意 p/q 分母，证明原题严格逼近下界。第二配题通过真实指数整数幂恒等式以及 Rat.cast_zpow 覆盖任意非零整数正负指数，复用已证明的 e 无理性推出 e^(1/m) 无理；以标准库的 sqrt2 无理性及真实平方2展示相反方向逻辑不可用，不对一般 e 的整数幂无理性另作未经证明的断言。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与当前原文、配答字节一致；本地主线62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6 单模块严格编译，六个公开声明公理复验均为允许标准公理子集；两个完整配题对象，无部分项。未修改公共入口、未做全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.EulerRationalExercises
python3 verify_sources.py --index source-anchors/book-classical-number-theory/euler-rational-exercises.jsonl
```
