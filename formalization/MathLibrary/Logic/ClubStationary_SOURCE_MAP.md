# 正则不可数基数上的 club、对角交和 Fodor 引理：形式化来源

- [稳定锚文稿](../../source-anchors/book-club-stationary/01-club-stationary.md) 与 [独立来源索引](../../source-anchors/book-club-stationary/club-stationary.jsonl)。
- `MathLibrary.Logic.ClubStationary` 覆盖《逻辑与集合论》定理 19.2、19.3 和 20.2，三个源对象、三个锚定声明。Mathlib 已有序数、基数、正则性与上确界界限工具，直接复用；检索不存在这些完整 club/驻集定理，Mathlib 的 `Ordinal.FixedPoint` 也将一般 club 交注明为未完成的扩展。
- `Club` 精确用初始序数的子集、非零极限点下的实际序数上确界和严格无界性定义；内部引理证明上确界条件等价于严格共尾。这不是将闭性直接替换成未核验的弱条件。`Stationary` 要求域包含在初始序数下且与每个 club 相交。
- `club_intersection` 构造相对空间中的小族交，空索引时为全空间，无需非空假设；每轮实际选择各成员并构造后继，正则性保证每一步、可数严格增序列的极限在域内；逐项共尾与闭性推出交中有任意高的点。
- `diagonal_intersection` 对任意真实编号 i<κ 的 club 族构造对角交，并验证闭性与无界性。每轮取当前点严格以下的指标（与原文取至当前点同样可在极限前最终覆盖任意较低指标）；以小族有界严格上确界、后继及可数极限证明，并没有假设 club 族正规性。
- `fodor` 用明确在 S 上的压低函数（S 的子类型到 κ 下严格初段）及实际驻性，引出避开每个纤维的 club，调用前一已证明定理形成矛盾。原文不含零条件保持在签名中，尽管严格压低性本身已蕴含这一点。结论是真正的驻纤维而非仅不可数或无界纤维。
- 两个源章在固定修订 `9d25a70dae453d22eb61256702227f264994e9b6` 的章文件 SHA-256 与历史独立审核时精确相同。19.1 和 20.1、20.3 及习题不在本轮形式化计数内；未建立迫使语义或模型构造。
- 定向复现：`lake build MathLibrary.Logic.ClubStationary`；`python3 verify_sources.py --index source-anchors/book-club-stationary/club-stationary.jsonl`（在 formalization 目录）。本批不改共享入口或共享来源索引。
