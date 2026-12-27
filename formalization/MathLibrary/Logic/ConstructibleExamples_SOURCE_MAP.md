# 可构造层具体初段、首次出现及 Def 反例：形式化来源

- [稳定实际源书域锚](../../source-anchors/book-logic-and-set-theory/17-constructible-examples.md) 与 [独立源索引](../../source-anchors/book-logic-and-set-theory/constructible-examples.jsonl)。
- 固定修订 dea445f3a2bc0b0ee7af880891724509c0231dc1；第17章 SHA256 0e7b89f4c42f994575c1fdc8ed7fd89aef49b5a0df4a73d7e14630594b9acc82，五完整答案聚合 SHA256 74b8f08479e7888def7af39b6ff8a617f7e4789329c8aeea1ef79cf455207267，均精确等于严格独立已审核冻结记录。只读固定 Git 配对原文，不读取或改动共享活动答案。
- 直接复用 ConstructibleCardinality (4e189bdc0ec5e98a7d506171c3b3b6076a3766d5) 的实际构造层基数，ConstructibleHierarchy (60361a81b1be76b3fb220e8f6b2d471c9b3838da) 的完整实际递归、传递、单调性与真实序数部分，ConstructibleInitialStages (6b08edaa632ef245dd1a629c63e8ca667fc9b4e8) 的真正 Def、实际相对语义定义代码，转递 FiniteLevyReflection (2978ffe99a05a139464eec10d8da85c76dcfe81a)。Mathlib 真 ZFSet 分离、幂集、单点、序数表示、基础不自属、基数及可数满枚举直接复用。未发现 Mathlib 有这一具体自定义源结构的相应教材配对题，既有一般层级和基数结果不重复计数。
- 17.1：实际公开的真、假、单元素参数代码，以实际 Relative 语义逐成员得空、全域、单点。任意真实 Def 成员是域子集，用实际子集分类穷举空、一、二元素域，配四公式给完整 L0–L3。另由单点 b 含 b 但不含空排除传递性与序数性质，不把非序数形状漏掉。
- 17.2：在实际 M={{∅}} 上用真实单点 Def 分类计算两个真成员，实际 b 成员但非 M 子集，故 b 不是 Def 成员；M⊄Def M、非传递、实际相对分离结果空，全部证明。
- 17.3：实际 α 的 first birth 使用已证序数部、α 不自属、单调性排除所有 β≤α；实际 Lα 的 first birth 通过真正恒真式定义取全域及正则性，再单调性排除早层。后者不依赖 Lα 是序数。
- 17.5：每个真实自然数序数 j+2 的真正单点 p_j，通过实际 first birth 与合法参数 Def 单点代码进入 Lω；真实单点不同、非传递进而非序数，故不在 ω。已证基数定理给真实 Def(Lω) 的基数 ℵ₀，实际非空后用 Mathlib 可数满枚举 D。实际对角分离 M=ω∪{p_j:p_j∉D_j}（与原定义 S 对应）在 Lω 中，逐成员证明传递性及 p_j∈M ↔ p_j∉D_j；若 M 位于 Def 的实际满列表，将产生矛盾。真恒真代码使 M∈Def M，于是两个真实传递结构包含但 Def 不单调。没有假设所需反例或对角结果。
- 4 个实际完整配对习题 / 4 个独立内核锚声明；17.4 不在本批，未机械编码独立 ZF 内部公理体系。实际书域唯一17页，未改旧批或共享聚合。复现：formalization 内 lake build MathLibrary.Logic.ConstructibleExamples；python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/constructible-examples.jsonl。
