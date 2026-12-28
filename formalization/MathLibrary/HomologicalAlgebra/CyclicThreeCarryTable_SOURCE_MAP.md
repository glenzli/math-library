# C₃ 进位表与真实非零二次上同调类（练习31.4）

来源：《同调代数》第31章 [练习31.4](../../../books/homological-algebra/31_group_extension_spectral_sequence_and_five_term_transgression.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，76–80行，`ch31-ex04`，区间 SHA256 `fc380269411127240c8e99298d50717169390f49b8f6e361ed8cd22b510c565f`，整章 SHA256 `a642e30872f6b0a4537f5695040b02c022ee95f2f3b5cf7b7233410b77e503b4`。

配对 [练习31.4 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十一章)，1103–1115行，`ch31-ex04-answer`，区间 SHA256 `a13776779c3d72bce450677ea430186299b03329d45cefa8d781646a81c22c76`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文进位公式及论证上下文48–52行区间 SHA256 `f29b3ab14a1f362af9ae0c9b9615a9cad16a1ca7abe655b1e3c533c55cb1eebf`。这三个唯一精确区间在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）和当前工作树逐字一致。

[Lean 源码](CyclicThreeCarryTable.lean) · [局部来源索引](CyclicThreeCarryTable_SOURCE_INDEX.jsonl)

## 实际数学对象

- `G` 是实际循环群 `Multiplicative (ZMod 3)`，`coeff` 是真实 Mathlib 平凡表示 F₃；`g0,g1,g2` 是精确的三个标准归约代表，`g_cases` 证明穷尽。
- `xi` 就是两归约代表整数和除以3的进位，再模3；`xi_table` 核证九个坐标 000/001/011，`xi_cocycle` 逐一证明全部27组三元组满足真正 `cocycles₂` 条件。
- `boundary_apply` 是对任意函数 C₃→F₃ 的真实 Mathlib `d₁₂` 公式；`g0g1/g1g1/g2g1` 验证循环置换。`column` 取 b=1 的列和。`boundary_column` 用实际环恒等式，把任意 u 的余边界列和化为 3u(1)=0；`xi_column` 则核证列和为1。因此 `not_coboundary` 证明真实 `coboundaries₂` 不包含该二上链。
- `xiClass` 是实际 groupCohomology `H2π` 的像，`xiClass_ne_zero` 复用标准 `H2π_eq_zero_iff` 给出真实 H² 非零类，而非自造商或抽象数表。

这是完整练习及配答，并得到真实非零上同调类。未声称一般 p、H² 维数或谱序列传递 d₂ 的额外定理；未触及其他旧受限/不一致范围。只本地验证冻结，06:00以后不提交不推送。
