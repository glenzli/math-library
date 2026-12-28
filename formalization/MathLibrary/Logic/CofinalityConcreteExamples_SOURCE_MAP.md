# 五个具体序数及共尾见证

- 原教材固定 rev `dea445f3a2bc0b0ee7af880891724509c0231dc1`，
  `books/logic-and-set-theory/19_cofinality_and_club_diagonal_intersections.md`
  44–48；实际配对答案 SOLUTIONS.md 1024–1028。章节 SHA256
  `83f98691513da3b33968b29b643499f8e0a206c0e59615ee9fc3b3528b9e6d50`，
  全5对答案聚合 SHA256
  `05b91b76ac1a253624bd134966a311d080d86fa7a36ed676dbe975f58a1dbb72`，
  均匹配独立严格审核冻结字节。只读固定 Git 原文。
- 直接使用 Mathlib 已有的真实 ordinal.cof、cof_omega0、正常映射共尾性保持、
  cof_add、cof_omega_one、cof_add_one 等一般定理，以及实际 ordinal iSup
  对自然数、右乘、右加的连续性；已有标准定理不重复实现或计数。
- 原具体教材题目新增的是一套完整配对验证：对实际序数 ω、ω²、ω₁+ω，
  明确构造实际三条指定自然数序列 n、ω·n、ω₁+n，逐项域界、严格单调、
  真实上确界和真正共尾性皆证明；任意实际有限子集合通过其最大成员及更大序列项
  给严格上界（空集亦给见证）。实际 ω₁ 中任何可数真子集由非空自然数满枚举和
  共尾基数 ℵ₁ 给真实 sSup<ω₁；空集也处理。五个具体共尾基数均在主定理明确
  等式中。实际 ω₁ 是后继 ω₁+1 的唯一最大点给真单元素共尾见证。
- 一个完整实际原题、一个锚；独立补充页 N.1 在实际书域，不改旧锚与原教材章。
  外部 Lean 的真实序数数学、标准公理检查；不声称内部无选择 ZF。
- [源索引](../../source-anchors/book-logic-and-set-theory/cofinality-concrete-examples.jsonl)，
  复验 `lake build MathLibrary.Logic.CofinalityConcreteExamples` 和
  `python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/cofinality-concrete-examples.jsonl`。
