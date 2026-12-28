# 二变量多项式导子（练习22.5）

来源：[同调代数第22章练习22.5](../../../books/homological-algebra/22_hochschild_bar_resolution_and_yoneda_cup.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，103–107行，`ch22-ex05`，区间 SHA256 `f4dfe1914c88829f0adc593d8b5817bea871650f35a1390cf0388872c4e24620`，固定整章 SHA256 `060fb2cd7a833f4be30ee43056f0001edf85f6f90513bba8f8e3bd2365eacde4`。

配对 [练习22.5 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十二章)，756–764行，`ch22-ex05-answer`，区间 SHA256 `884bf64217591775db0d13a296ed08f9689b01257b676d548a697f2bdee93b82`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。导子条件与单变量公式上下文49–53行 SHA256 `835aeded1f1a71bae13131cc36b7850729d33160d3b58d192247bcc0c1297ed9`；这些精确区间在 HEAD、独立严格数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 与当前逐字一致。本题不依赖相邻22.4题解。

[Lean 源码](PolynomialDerivationExample.lean) · [局部来源索引](PolynomialDerivationExample_SOURCE_INDEX.jsonl)

- 直接复用 Mathlib 的真实 `Derivation`、`pderiv`、`MvPolynomial.derivation_ext`、`Derivation.leibniz/leibniz_pow` 和 `MvPolynomial.X_ne_zero`，不重新实现库的通用定理。
- `prescribed` 是实际导子 p∂u+q∂v；两生成元取值及 `exists_unique_values` 确认任意 p,q 确有唯一导子。`monomial_derivative` 给任意 i,j 的真实单项式微分。
- `exampleD` 取 p=v²,q=u，`concrete_derivative/any_derivation_formula` 证明实际 D(u³v²)=3u²v⁴+2u⁴v。 `example_nonzero` 由 D(v)=u≠0 得非零；`char_two_formula/char_two_nonzero` 在正式特征2条件核证化简及仍非零。
- 完整题答，仅具体多项式导子计算。18 个真实 Lean 声明、标准公理和精确来源核验，仅本地冻结，无提交推送。
