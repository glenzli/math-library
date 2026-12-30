# 平方根 m²+2 的真实周期二

对应[第十九章配题19.3](../../../books/classical-number-theory/19_sqrt_continued_fraction_periodicity_and_return_state.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十九章)、[Lean模块](SqrtCFPeriodTwo.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/sqrt-cf-period-two.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ar-sqrt-cf-period-two.md)。

任意 m≥1 的自然数 m²+2 严格介于相邻平方且非平方，真实整数部 m。从已验真实全商整数递推算首三实际状态(m,2),(m,1),(m,2)，首全商(√D+m)/2严格介于m与m+1/2，第二全商√D+m，故实际数字为m、2m。首状态与第二状态不同，第三返回。实际全商递推证明全部正索引周期二及约模表示，进而实际Mathlib连分数流交替m/2m；两实际数字不等排除更短正周期。原配答完整，无假定周期。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单模块严格编译，三公开声明独立公理复验仅标准公理，一个完整配题。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SqrtCFPeriodTwo
python3 verify_sources.py --index source-anchors/book-classical-number-theory/sqrt-cf-period-two.jsonl
```
