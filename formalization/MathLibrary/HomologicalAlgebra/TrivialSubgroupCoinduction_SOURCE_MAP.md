# 底子群余诱导的全函数空间（练习15.3）

来源：[同调代数第15章练习15.3](../../../books/homological-algebra/15_bar_resolution_and_shapiro.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，154–158行，`ha-shapiro-trivial-subgroup`，区间 SHA256 `7b0b8b35bfb1c00b8280cb2cae07091d2f9bfaa5fac7c313b56727caa124a89a`，固定整章 SHA256 `f9c53d82c81421bb08588384f1072dd6d715387dd04644045427a7e00846b675`。

配对 [解答15.3](../../../books/homological-algebra/SOLUTIONS.md#第十五章)，432–436行，`ha-shapiro-trivial-subgroup-solution`，区间 SHA256 `8dcd3a6b72c59a764649e54bd114ba25a450b43e202678d900583a9c2bf3e95b`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。余诱导定义71–75行 SHA256 `6d996282e0e7dc5df12b22288d2202046fcfe7cbe8aa76fe2e0bafeb47f378b5`，Shapiro定理87–90行 `f9a6128204d4fd1b6eb2029abad1b207a13b954fa2d4c569e0a3b24157591039`；各精确区间在 HEAD、独立数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前逐字一致。

[Lean 源码](TrivialSubgroupCoinduction.lean) · [局部来源索引](TrivialSubgroupCoinduction_SOURCE_INDEX.jsonl)

- `induced` 是真正 Mathlib 余诱导 Rep.coind，`every_function` 核证任意函数满足实际余诱导条件，`functionEquiv` 给与全体 G→N 函数的整数线性等价，`action_formula` 核证实际右平移。
- `invariant_constant/constInvariant` 直接用在单位元处取值刻画常值函数，`invariantEquiv` 是真实固定子模与 N 的双向线性等价。`H0Coordinates` 是真实 groupCohomology H0 与 N 同构。
- `positive_vanish` 直接复用标准 Mathlib Shapiro `coindIso` 和 `isZero_groupCohomology_succ_of_subsingleton`，核证所有实际正次群上同调对象为零。没有有限群或有限支撑限制。
- 完整具体题答，不重写库的 Shapiro 一般定理。11 个真实 Lean 声明、标准公理和精确来源核验，仅本地冻结，无提交推送。
