# S₃ 对换子群的右陪集余诱导上同调（练习15.4）

来源：[同调代数第15章练习15.4](../../../books/homological-algebra/15_bar_resolution_and_shapiro.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，160–164行，`ha-shapiro-permutation-module`，区间 SHA256 `96233e57c98ee1f986b89dc63e07e0428c0732bfc2d313dd205cd2289c184c0f`，固定整章 SHA256 `f9c53d82c81421bb08588384f1072dd6d715387dd04644045427a7e00846b675`。

配对 [解答15.4](../../../books/homological-algebra/SOLUTIONS.md#第十五章)，438–442行，`ha-shapiro-permutation-module-solution`，区间 SHA256 `a09e6c18aa3b2a3e1baba233d9f20c7a94e6ed953713da6e547158f00f5897d7`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。余诱导定义71–75行 SHA256 `6d996282e0e7dc5df12b22288d2202046fcfe7cbe8aa76fe2e0bafeb47f378b5`，Shapiro陈述87–90行 `f9a6128204d4fd1b6eb2029abad1b207a13b954fa2d4c569e0a3b24157591039`；以上各区间在 HEAD、独立数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前逐字一致。

[Lean 源码](ShapiroSymmetricThreePermutation.lean) · [局部来源索引](ShapiroSymmetricThreePermutation_SOURCE_INDEX.jsonl)

- 精确原题160–164行、题解438–442行、定义71–75行及Shapiro陈述87–90行在固定HEAD、独立数学审校冻结树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 和当前逐字一致。Mathlib实际 Rep.coind、QuotientGroup.rightRel、函数Quotient.lift及逆映射构造整数线性等价；rightTranslate 由实际右侧乘法下降到陪集商，action_formula 精确对齐原余诱导作用；right_translate_transitive 对每个真实陪集显式给代表，固定函数常值与常值函数固定给直接 H⁰ 识别。S₃=Equiv.Perm (Fin 3)，任意 i≠j 的实际子群 Subgroup.zpowers (Equiv.swap i j)；真实对换阶2、子群生成和基数2均核证，未假设结论。实际周期差分为0、群范数为乘2，直接复用固定HEAD已经存在的 CyclicGroupTrivialCoefficients.lean（SHA256 eb95d20c29056cde30ebac925ed837ba077666cb46ad63e3aa5d2105942043fa）及Mathlib标准Shapiro coindIso，核证 H¹ IsZero 与 H²实际 ModuleCat ℤ ZMod 2 同构。完成整题及配对题解；不重写一般Shapiro或周期分解。
- 28 个真实 Lean 声明，pinned Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6，标准公理及精确源核验。仅本地冻结，不提交或推送。
