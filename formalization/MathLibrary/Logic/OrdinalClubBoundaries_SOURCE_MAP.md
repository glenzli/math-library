# 奇异初始序数的无交 club 与尾段对角交：形式化来源

- [稳定锚文稿](../../source-anchors/book-logic-and-set-theory/19-ordinal-club-boundaries.md) 与 [独立来源索引](../../source-anchors/book-logic-and-set-theory/ordinal-club-boundaries.jsonl)。
- 固定源修订 dea445f3a2bc0b0ee7af880891724509c0231dc1。《逻辑与集合论》第19章章节 SHA256 83f98691513da3b33968b29b643499f8e0a206c0e59615ee9fc3b3528b9e6d50、5题完整题解集合 SHA256 05b91b76ac1a253624bd134966a311d080d86fa7a36ed676dbe975f58a1dbb72（精确匹配独立严审冻结记录）。只从固定旧 Git 快照读取，不访问或改动正在共享的 SOLUTIONS。
- 直接复用已冻结真实 ClubStationary（树 1485bb96f1e9512171424edef1941b5f709736d2）的实际初始序数 Club 与 diagonal 定义，不重证19.2、19.3。Mathlib 已有 aleph_limit、iSup_ord、ord_aleph、cof_omega、cof_omega0、有限集合的 csSup_mem、实际序数的后继/极限分类和右加法极限性质；直接用于原练习而没有重写标准引理。未查到具体的两例完整结论。
- `singular_disjoint_clubs` 对应练习 19.4、题解1042–1046行。真实构造 `parityPoint e n=(aleph (2*n+e)).ord`、`parityClub e=range parityPoint`，e=0或1 给源文指定集合。真实 aleph 极限连续性和自然数放大证明两列实际无界于 (aleph ω).ord。任意 δ 严格低于该初始序数，取较高序列项，其下严格递增序列指标被有限自然数初段界住，实际交集有限；有限且非空的交集上确界必属交集，故不能等于 δ；空交集上确界零。于是实际 Club 定义成立。两个实际初始序数相等蕴含 aleph 编号相等，奇偶自然数矛盾。真实共尾性为 ℵ₀，严格低于原基数，证非正则。完整对应两个明确的具体闭无界集及不适用原因。
- `omega_one_tail_diagonal` 对应练习 19.5、题解1048–1052行。精确 `omegaTail κ i` 为 a<κ.ord 且 i+ω≤a，复用真正存在证明参数的全部 i<a 的 diagonal 定义。零的条件空；任意后继点取其前驱失败，非零极限点由每个 i+n<a 和 Ordinal.add_le_iff_of_isSuccLimit 得 i+ω≤a。这是集合等式（两个包含），一般初始序数结果再特化第一不可数初始序数，实际域明确保留。没有假定对角交结果或只证明单向。
- 两道实际习题及其配对答案的完整指定数学结论；不扩大为19章全部习题或内部ZF/choice论证。两锚、两声明，真实书域唯一编号19页；保留先前所有文件、共享聚合。
- 复现：formalization 中 `lake build MathLibrary.Logic.OrdinalClubBoundaries` 与 `python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/ordinal-club-boundaries.jsonl`。
