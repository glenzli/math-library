# Niven 方法的 π² 无理性及 π 无理性

本批对应[第十七章17.3原定理及证明](../../../books/classical-number-theory/17_irrationality_of_e_and_pi_squared_by_small_integers.md)，[Lean模块](NivenPiSquare.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/niven-pi-square.jsonl)和[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ac-niven-pi-square.md)。

原文第32–63行的全部定理结论：π²无理，从而π无理。形式化使用原证明的实际Niven多项式及偶阶导数交错和：在 π²=a/b、b>0 前提下，逐项展开、利用阶乘整除及幂次消去证明任意偶阶导数在零端点为整数，反射证明另一端点相等，进而由已核验的多项式微分方程及正弦积分边界恒等式得到实际积分是整数。积分严格为正，并被 2(a/4)^n/n! 控制，后者趋于零，导致整数矛盾。不使用现有π无理性来推出π²无理性。最终同时证明两项原文结论。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，当前原文与固定版一致；本地主线62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译；八个公开声明公理均为标准公理子集；一项完整原定理对象，无部分项。未修改公共入口、未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.NivenPiSquare
python3 verify_sources.py --index source-anchors/book-classical-number-theory/niven-pi-square.jsonl
```
