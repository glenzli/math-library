# 自由阿贝尔群 ℤ² 的交叉同态与一次上同调（练习15.2）

来源：[同调代数第15章练习15.2](../../../books/homological-algebra/15_bar_resolution_and_shapiro.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，148–152行，`ha-bar-commuting-generators`，区间 SHA256 `8426754bac4a3ae6b438cb29f14732bd9fc1d185e69f13f0c56a0a220679163b`，固定整章 SHA256 `f9c53d82c81421bb08588384f1072dd6d715387dd04644045427a7e00846b675`。

配对 [解答15.2](../../../books/homological-algebra/SOLUTIONS.md#第十五章)，417–430行，`ha-bar-commuting-generators-solution`，区间 SHA256 `64a5826e714b145ab2c12a514da7deff88f38254c9eae623e9306fb6d3ef780a`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。核验上下文：46–55行 SHA256 `1fb6dc7d30e18d2f035e1e3f5f71a502b985527151b02684a5586058e8ed347b`；59–65行 SHA256 `82e34ef68f898c51104a17e3e657bdd0a567d083a79382bd7224888e89209467`。以上各精确区间在 HEAD、独立数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前逐字一致。

[Lean 源码](FreeAbelianTwoCrossedPairs.lean) · [局部来源索引](FreeAbelianTwoCrossedPairs_SOURCE_INDEX.jsonl)

- 精确原题148–152行、题解417–430行、非齐次余边界46–55行及低次识别59–65行在固定HEAD、独立数学审校冻结树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前逐字一致。G 是实际 Multiplicative (ℤ×ℤ)，任意阿贝尔群 V 和给定作用 Representation ℤ G V（等价于整数群环模）；g,h为真实生成元，coordinate_product 核证任意 s 的 g^i h^j 分解，generator_actions_commute 证明实际作用交换。action 从实际作用及逆构造 MulAut，使用标准 SemidirectProduct，lift_mul 给实际半直积乘法；真实关系线性映射 kernel Pairs 精确表示 (T−1)b=(U−1)a。lifts_commute 核证关系蕴含实际两提升交换；liftedSection 按整数幂公式构造真正群同态，section_right 核证第二投影恒等，section_g/h 核证生成元值。由真正截面左投影 cocycleFromPair 得到 Mathlib cocycles₁，证明存在；graph 将任一真 cocycles₁ 转为真实群同态图，cocycle_determined 用整数幂分解证明唯一；pairFromCocycle 用真交叉条件得到必要关系。cocycleCoordinates 为真正双向整数线性等价。principal 直接复用实际 d₀₁ 与 cocycles₁，principal_formula 核证主余边界对为 ((T−1)m,(U−1)m)；pairToH1 使用真实 H1π，证明满射及核恰为 principal.range，标准商核等价给真实 H1Coordinates (H1≅ModuleCat 对空间除以主对)。完整具体原题和配对解答；不重写 Mathlib 已有标准群上同调构造。
- 30 个真实 Lean 声明，pinned Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6，标准公理及精确源核验。仅本地冻结，不提交或推送。
