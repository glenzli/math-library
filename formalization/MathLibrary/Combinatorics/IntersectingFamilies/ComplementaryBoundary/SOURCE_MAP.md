# 相交族在互补边界的极值分类

本模块对应《相交族与位移法》第2章定理 2.4 的 `n=2k` 部分，以及例 2.1。教材固定于 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`，章节 SHA-256 为 `5b419aa57149184f2dcc2a48e3ef14da72cf5ba406dc00cdbb68ce5642d03457`。[教材来源](../../../../../books/msc-05-intersecting-families-and-shifting/02_star_uniqueness_and_reverse_shifting.md)

[来源索引](SOURCE_INDEX.jsonl)记录原文标题、行区间和两级 SHA-256。教材原文含 0 个稳定 `h-*` 锚点，隔离 Math Workspace 配置含 0 个 Lean 项目。

| 原文结论 | Lean 对应 |
| --- | --- |
| 中间层内不交等价于互补 | `disjoint_iff_eq_compl` 用补集包含关系和等基数推出相等。`intersecting_iff_at_most_one` 由此给出每对至多选一的双向条件。 |
| 最大大小等于互补对数 | `card_le_boundary` 将原族及其补集像放入同一中间层。`middle_choose_twice` 用 Pascal 公式和二项式系数的对称性把层大小写成两倍的经典上界。 |
| 最大当且仅当每对恰选一个 | `maximum_iff_complementary_choice` 证明原族达到上界恰当且仅当它与补集像覆盖中间层。反向证明同时给出任何这类选择确实相交。 |
| 上界可达 | `exists_boundary_maximum` 固定一个标号，选取每对中含该标号的一员。 |
| 四点反例 | `triangle_boundary_example` 验证三个二元集的大小、极值性、互补选择与无公共标号。`maximum_singletons_have_common_label` 给出 `k=1` 的边界，从而四点是正参数下最小的这种例子。 |

代码用 `Fintype.card α` 表示 `n`，用 Mathlib 的 `Set.Sized` 表示一致性。补集像直接使用 `Finset.compls`。Mathlib 的 `Set.Sized.isAntichain` 识别一致族的不含关系，`Finset.erdos_ko_rado` 给出一般上界。本模块证明中间层的双向分类和可达性。

定理 2.4 整体登记为部分完成，其中 `n=2k` 且 `k≥1` 的结论已完整覆盖。`n>2k` 的等号分类留待独立来源登记。例 2.1 的三个集合用 `Fin 4` 的标号 1、2、3 表示，标号 0 对应原文其余的一个标号。

复核使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。将严格编译得到的私有 `.olean` 根放在 Lake 解析后的 `LEAN_PATH` 首位，再从 `formalization/` 运行 `python3 verify_sources.py --index MathLibrary/Combinatorics/IntersectingFamilies/ComplementaryBoundary/SOURCE_INDEX.jsonl`。
