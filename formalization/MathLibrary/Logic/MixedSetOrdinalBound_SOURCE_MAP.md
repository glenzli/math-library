# 任意混合集合的实际序数成员严格上界

- 原教材固定 rev `dea445f3a2bc0b0ee7af880891724509c0231dc1`，
  `books/logic-and-set-theory/13_ordinals_and_transfinite_recursion.md`
  106–110；匹配原 SOLUTIONS.md 793–799。
  章节 SHA256 `b7a4ed0e4e8d94cf732c5fda820df0d4da9fb8472320d9a998b5bc618d78380d`，
  全5对答案聚合 SHA256
  `bc03bcc246a2e3e2e2d027b3770225d1fbb19048d7ef4d7c2e9773d663ba83c3`，
  均与独立严格审核冻结字节匹配。
- 直接复用 Mathlib 的实际 ZFSet.sep、sUnion、insert、IsOrdinal、
  传递序数集合刻画、实际序数成员亦为序数、序数子集比较、实际后继及
  集合无自成员标准事实，不重复计数这些基础定理。
- 新增原具体完整习题的实际混合集合构造：允许任意真实 S 及非序数成员；
  ordinalPart 精确由真正分离获得，真实 union δ 为传递的序数集合，
  所以是真序数，真实 successor γ 也是真序数且 δ∈γ。任意实际 S 中的
  真序数 β，逐成员得 β⊆δ，继而 β∈γ，γ 本身若在 S 则 γ∈γ，
  故 γ∉S。空分离集分支给确切实际序数1。全体序数不存在集合的旧结论
  在这里依原答案的实际传递性证明补齐配对完整性，不单独算为新对象；
  不重复此前15.5的序数秩上界作为新结果。
- 一个完整原题、一个锚；实际书域补充 O.1，不增加教材章或更改原锚。
  本题外部真实 Lean ZFSet 语义、标准公理检查，并非内部无选择 ZF 元理论。
- [源索引](../../source-anchors/book-logic-and-set-theory/mixed-set-ordinal-bound.jsonl)；
  复验 `lake build MathLibrary.Logic.MixedSetOrdinalBound` 与
  `python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/mixed-set-ordinal-bound.jsonl`。
