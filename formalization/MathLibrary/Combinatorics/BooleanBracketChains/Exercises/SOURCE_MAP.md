# 布尔格括号配对的五道练习

本模块对应《序集与格》第 59 章习题 59.1–59.5 和各自题解。索引沿用教材的 `ch59-ex01` 至 `ch59-ex05` 标识，并核对每块题解的 `data-mb-for`。源固定在修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`，每道题及对应答案均保留文件和行段 SHA-256。五组配对块的 Math Workspace 原生对象锚点数为 0。 [习题](../../../../../books/ordered-sets-and-lattices/59_boolean_bracket_matching_and_explicit_symmetric_chains.md) · [题解](../../../../../books/ordered-sets-and-lattices/SOLUTIONS.md#第五十九章)

| 练习 | Lean 核验 |
| --- | --- |
| 59.1 | `exercise_one_record` 验证实际配对、未配位置和未配一。`exercise_one_chain` 给出按游标排列的五个字串，并定位原字串。`mem_chainWords_iff` 与 `exercise_one_covers` 分别证明链表穷尽同记录字串及连续项的覆盖关系。Lean 的下标从零开始。 |
| 59.2 | `paired_left_pending` 证明未来配对的左端仍在此前的实际栈中。`paired_right_pops_top` 将当前实际配对还原为一次栈顶弹出。`exercise_two_stack_contradiction` 用栈顶最新的次序推出矛盾。 |
| 59.3 | `exercise_three_counts` 与 `exercise_three_length_table` 核得链数 $1,5,9,5$ 和链长 $7,5,3,1$。`exercise_three_weighted_total` 与 `exercise_three_total_chains` 核对 $64$ 个点与 $20$ 条链。`exercise_three_endpoints` 核对全零、全一端点，`exercise_three_middle_singleton` 核对中层起始链。 |
| 59.4 | `exercise_four_record_at_first_pair` 核对 $010$ 在第二位弹出第一位及其实际记录。`exercise_four_empty_chain` 枚举空记录的四个字串，`exercise_four_equal_rank_different_records` 验证 $010$ 和 $100$ 同秩而记录不同。 |
| 59.5 | `exercise_five_records` 核对同一原坐标字串的两种实际读序。`exercise_five_chains` 将两种读序下两个中层字串所在的链都写回原坐标。`readWord_rank` 和 `readWord_record_range` 证明换序保持秩及实际记录集合，并由此保持各起秩的链数。 |

算法和秩层计数沿用 [栈配对与分链](../Matching.lean) 和 [起点秩计数](../RankCounts/ChainStarts.lean)。
