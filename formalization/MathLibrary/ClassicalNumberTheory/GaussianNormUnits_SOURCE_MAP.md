# 高斯整数真实环、范数和四单位

对应[第二十一章定义21.1](../../../books/classical-number-theory/21_gaussian_integer_euclidean_factorization_and_prime_splitting.md)、[Lean模块](GaussianNormUnits.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/gaussian-norm-units.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bd-gaussian-norm-units.md)。

真实Mathlib GaussianInt 是 Zsqrtd (−1)，固定真实复数嵌入及其单射、共轭一致、非负范数、乘法范数、范数与共轭乘积、共轭坐标八个标准声明直接复用。四本地声明证明实际范数就是整数坐标平方和、实虚坐标(0,1)平方为−1及无零因子、平方和一迫使两坐标之一为零而另一为±1，从而所有真实单位恰四个，且每一个共轭为逆。没有重复定义GaussianInt或一般范数。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，十二公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.GaussianNormUnits
python3 verify_sources.py --index source-anchors/book-classical-number-theory/gaussian-norm-units.jsonl
```
