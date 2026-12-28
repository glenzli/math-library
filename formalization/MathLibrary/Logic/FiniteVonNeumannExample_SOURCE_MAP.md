# 初始四个累积层：真实有限 ZFSet 例题

- 原教材固定 rev `dea445f3a2bc0b0ee7af880891724509c0231dc1`，
  `books/logic-and-set-theory/15_cumulative_hierarchy_and_rank.md` 52–56；
  实际配对答案 `SOLUTIONS.md` 863–872。
- 第15章 SHA256 `a5e106395c39c5ce755e09d325307f580ac3a2688b5b8a4ec17b18feedd3b3a8`，
  全部5对冻结答块聚合 SHA256 `21d1bb0cba2b73be7f83f4b5fdd28621cb5b6da417181af6032211e238d95d76`，
  均匹配独立严格审核冻结字节。具体原题和解答的行区间、哈希见
  [源索引](../../source-anchors/book-logic-and-set-theory/finite-von-neumann-example.jsonl)。
- Mathlib 已有一般真实 ZFSet 累积层构造、层递推、秩与成员关系、层基数及
  finite preBeth，以及真正序数后继的集合表示，直接复用，不把这些标准定理
  作为新增对象重复计数。未发现 Mathlib 已直接提供原题四个具体真实成员列表。
  各私有引理依实际 ZFSet 子集与成员数种情况作外延证明，明确列出真正双元素集
  的四类子集，不以普通 Fin 值表示替代实际集合；由实际后继层为真幂集逐步得
  V1、V2、V3 的具体集合等式。基数公式计算实际 V3.card=4、V4.card=16。
  真实 Ordinal.toZFSet 两次后继表示给序数2的精确成员，rank_toZFSet
  回到实际秩2，证首属 V3，且任意 β≤2 都不属 Vβ。
- 一个完整实际原题、一个对应锚，实际书域附录 M.1 是对第15章的索引补充，
  不增加教材章数或修改已发布锚。
- 本题是外部 Lean 的真实集合论标准数学；不声称内部无选择 ZF 元数学。
  复验 `lake build MathLibrary.Logic.FiniteVonNeumannExample` 和
  `python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/finite-von-neumann-example.jsonl`。
