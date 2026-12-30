# 普通平方范数正负一方程的真实周期奇偶和最小索引

对应[第二十章定理20.3](../../../books/classical-number-theory/20_pell_equations_and_positive_quadratic_units.md)、[Lean模块](PellPeriodParity.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/pell-period-parity.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bc-pell-period-parity.md)。

任意D≥2非平方、正整数范数e=±1解，由真实整系数范数式得既约，严格逼近误差公式给 |√D−u/v|<1/(2v²)，精准调用Mathlib Real.exists_convs_eq_rat，既约分数唯一性恢复真实渐近分子分母。实际渐近分数平方范数及真实约化状态Q>0，双向得到范数±1恰在真实Q=1的正时间发生、符号严格为(−1)^j。实际Q=1由已验最小周期ℓ整除判据刻画。实际分母非减由已验首步及后续严格递增给出，从最小符合规定的正时间得最小分母，再由整数平方比较得最小正分子。偶ℓ的正一最小在j=ℓ，奇ℓ时在j=2ℓ；负一存在当且仅当ℓ奇，最小j=ℓ。另有无条件正一存在。正时间j对应实际连续分数下标j−1，没有把抽象序列或预设解代替真实对象。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，六公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PellPeriodParity
python3 verify_sources.py --index source-anchors/book-classical-number-theory/pell-period-parity.jsonl
```
