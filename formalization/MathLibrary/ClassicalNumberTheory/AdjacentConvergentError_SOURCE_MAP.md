# 相邻归一化误差与大部分商

本批对应 [第十四章式（14.2）及练习14.1](../../../books/classical-number-theory/14_best_irrational_approximations_and_hurwitz_constant.md)，[配答](../../../books/classical-number-theory/SOLUTIONS.md#第十四章)，[Lean 模块](AdjacentConvergentError.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/adjacent-convergent-error.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-l-adjacent-convergent-error.md)。

从实际 Mathlib 渐近分数的相邻行列式及非零反号误差，消去输入实数，逐一取绝对值得误差拼满一的恒等式；分母正性与单调性给出分母比至少一，加权式由重分组推出。练习使用实际部分商的整数条件及分母递推推出分母比至少二，进而多项式非负给出 u+1/u≥5/2>√5，与两误差同时不小于阈值时的加权恒等式矛盾。保持配答要求的相邻加权论证，不以单项估计替代。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与本地主线 62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a、工作区两份教材原文件字节相同。固定 Lean 4.29.1、Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。复用前批四个未变隔离 olean，本模块严格单目标编译；五个公开声明（含归一化误差定义）公理复验，仅标准公理。新增两个完整对象（公式、配题各一），无直接标准库复用、无部分项。未修改公共入口，未全量编译。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.AdjacentConvergentError
python3 verify_sources.py --index source-anchors/book-classical-number-theory/adjacent-convergent-error.jsonl
```
