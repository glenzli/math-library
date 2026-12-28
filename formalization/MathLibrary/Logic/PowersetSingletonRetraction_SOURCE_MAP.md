# 幂集到原集合的真实单元素退缩图：完整配对题

- 原教材固定 rev `dea445f3a2bc0b0ee7af880891724509c0231dc1`，
  `books/logic-and-set-theory/02_countability_and_cantor.md` 140–144；
  实际原配对答 SOLUTIONS.md 105–111。章节 SHA256
  `44961290bc010c48a8262751ef74002ccc0b1254545c858220d3e77b027e5e83`，
  全5对冻结答案聚合 SHA256
  `ba612f37bb577ac64bfd141d025425aa09744faf0dbab9876127ed67e073cba5`，
  与独立严格审核冻结字节一致。只读固定 Git 原文。
- Mathlib 已有真实 ZFSet.pairSep、Kuratowski pair、IsFunc、powerset、
  singleton_inj、card_powerset、cardinalMk_coe_sort、mk_le_of_surjective 和
  cardinal Cantor；直接使用标准定理，不重复一般 Cantor 证明。未发现原题
  明确默认值/单元素两支的实际 ZFSet 图及空值域条件作为现成库组合定理。
  无自定义仓库依赖。
- 定义实际 retractionGraph：true pairSep 在实际 P(A)×A 下限定 S={a}
  或 S 非任何 singleton 且 a=a₀。逐矩阵真实有序对成员 iff 条件。
  证明真实每个单元素 S 的唯一元素 a 属 A（实际 S⊆A），根据真 singleton
  注入性及不可能非单元素证明其图值唯一；对非单元素 S，由真实默认 a₀∈A
  给唯一值。真 IsFunc 全域与实际图单值都证明。每实际 a∈A 的 {a} 是
  真实幂集成员且图值 a，故真满射。A=∅ 时从实际 subset-empty 外延性
  得真 P(∅)={∅}；假想实际图函数性要求 ∅ 域元素有一个空值域成员，
  矛盾。因此实际图存在 iff A 非空。
- 反方向若有真实 A→P(A) 的满函数图，从其唯一值抽取实际成员类型函数，
  并证真实满射；由 Mathlib 现成真 cardinalMk_coe_sort 与 card_powerset
  及 Cantor 不等式直接排除。原题的方向差异均准确，没有独立重证 Cantor
  一般定理或把其重复算作新原题。
- 一个完整原配对题、一个实际书域 S.1 补充锚，不增加教材章节或修改过去锚。
  外部 Lean 真 ZFSet 数学、标准公理检验，并非内部无选择 ZF 元理论。
- [源索引](../../source-anchors/book-logic-and-set-theory/powerset-singleton-retraction.jsonl)。
  复验 `lake build MathLibrary.Logic.PowersetSingletonRetraction` 和
  `python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/powerset-singleton-retraction.jsonl`。
