# 素特征一元多项式的实际代数 de Rham 核与余核（练习25.5）

来源：《同调代数》第25章 [练习25.5](../../../books/homological-algebra/25_negative_periodic_cyclic_and_de_rham.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，84–88行，`ch25-ex05`，区间 SHA256 `eabc1562bf3a5eee2e62a38b3da0a3b8720927885cec2fb0aadfabc66fbecf82`，整章 SHA256 `116179ddb19564b2208f1ed1086c31cc4187129983145a0e5f959d3c06335592`。

配对 [练习25.5 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十五章)，896–900行，`ch25-ex05-answer`，区间 SHA256 `3b243d6216d8f388636244b7791569d7861839c9a5d5b32afa357ad475499329`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文46–50行（命题25.3 Euler 收缩）区间 SHA256 `b165013664d7a9324e731150dd5fa7e2b88096efddb893871e578dfac94ddfa2`。以上精确区间在固定 HEAD、严格独立数学审校冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726` 及当前逐字一致。

[Lean 源码](PositiveCharacteristicDeRham.lean) · [局部来源索引](PositiveCharacteristicDeRham_SOURCE_INDEX.jsonl)

- `formsIso` 通过实际 Mathlib Kähler 泛性质及真实多项式导子唯一性，证明真实 Ω¹≃k[x]；`formsBasis/higherForms_zero` 证明实际 dx 基与所有更高外幂为零。`dR` 就是实际 KaehlerDifferential.D，`dR_coord/dR_monomial` 证明和真形式导数、单项式公式精确一致。
- `ker_dR` 直接复用 Mathlib expand_contract/derivative_expand，识别真实核 k[x^p]。`derivative_range_iff` 严格通过逐支撑构造求积原像，确定真实导数像当且仅当缺失指数系数为零；`residueIndex_iff` 证明缺失指数恰为 p(n+1)−1。
- `residueProjection/Section` 构造真实有限支撑线性投影和截面。`range_dR_eq_ker` 是实际 Kähler 微分像与投影核相等，`H1Iso` 为真实余核与有限支撑空间同构，`H1Basis/H1Basis_monomial` 给真实基 [x^(p(n+1)−1)dx]。`residueSection_expand/H1_representative` 证明真实类代表为 k[x^p]x^(p−1)dx。
- `eulerContract/euler_degree_zero/euler_degree_one` 在任意特征对真实形式验证 Euler 收缩式；`positive_weight_not_unit/factorial_not_unit` 证明权重 p 与 p! 不可逆；`closed_Xp/Xp_not_constant` 给实际非平凡闭元。此处不能套用教材的特征零混合比较，不声称正特征替代比较或负循环群结果。
- 完整题答，51 个声明实际核验证，仅标准公理，无未证占位。已有 Mathlib 直接复用；只本地冻结，无提交推送。
