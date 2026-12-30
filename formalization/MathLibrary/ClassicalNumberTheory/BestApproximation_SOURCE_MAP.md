# 第二类最佳逼近

本批对应 [第十四章定理 14.1 与习题 14.2](../../../books/classical-number-theory/14_best_irrational_approximations_and_hurwitz_constant.md)，[习题配答](../../../books/classical-number-theory/SOLUTIONS.md#第十四章)，[Lean 模块](BestApproximation.lean)，[来源索引](../../source-anchors/book-classical-number-theory/best-approximation.jsonl)，[稳定来源锚](../../source-anchors/book-classical-number-theory/appendix-k-best-approximation.md)。

定理用相邻实际渐近分数的整数表示、行列式 ±1 及反号误差建立整数基。对任意整数分子及给定正分母范围，严格分析整数坐标，证明第二类误差下界和唯一等号。配题先验证平方根二的实际相邻渐近分数 7/5、17/12，再直接应用一般定理得全域最小值和唯一取等，不枚举分母。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，两份原文件与本地主线 62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a、工作区当前文件字节一致。工具链 Lean 4.29.1、Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。隔离编译三个既有连分数依赖及本模块，以 warningAsError=true 严格检查；五个新增公开声明仅使用标准公理。未修改公共入口，未作全工程构建。本批新增两个完整对象（定理、配题各一），零部分或标准库直接复用。

复验时构建本模块及导入后运行：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.BestApproximation
python3 verify_sources.py --index source-anchors/book-classical-number-theory/best-approximation.jsonl
```
