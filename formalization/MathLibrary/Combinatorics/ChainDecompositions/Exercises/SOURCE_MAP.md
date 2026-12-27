# 四点偏序的最优划分与五点偏序的匹配

本模块对应《序集与格》第三十六章练习 1、2 及其配对题解。索引保留发布修订 `32a22174cab00dc9d23eec24a82458d6df21a84c` 的整份文件和区段 SHA-256。固定快照的原生 Math Workspace 锚点数为零，题目与题解通过原有 Markdown Book 标识配对。[教材第三十六章](../../../../../books/ordered-sets-and-lattices/36_dilworth_mirsky_and_chain_decomposition.md) · [配对题解](../../../../../books/ordered-sets-and-lattices/SOLUTIONS.md#第三十六章)

| 教材区段 | Lean 对应 |
| --- | --- |
| 练习 1，第 65–69 行。题解第 1652–1660 行。 | `maximum_antichains` 证明最大反链恰为 $\{a,b\},\{b,d\},\{c,d\}$，宽度为二。`minimum_chain_count` 证明最少两条链，`optimal_partition_unique` 对所有两块划分比较其点的同块关系，验证唯一的一组链为 $\{a,d\},\{b,c\}$。`height_eq_two` 验证高度为二。`longest_ending_lengths` 和 `antichain_blocks_exact` 给出达到最少块数的两层 $\{a,b\},\{c,d\}$。 |
| 练习 2，第 71–75 行。题解第 1662–1671 行。 | `generated_by_hasse` 和 `covers_exact` 核对四条生成关系正是覆盖边。`cover_matching_maximum` 按公共右端和公共左端分组证明上界二，并以 $a_{\mathrm L}u_{\mathrm R},u_{\mathrm L}c_{\mathrm R}$ 取等。`strict_matching_maximum` 使用全严格比较关系及实际三边匹配 $a_{\mathrm L}c_{\mathrm R},b_{\mathrm L}u_{\mathrm R},u_{\mathrm L}d_{\mathrm R}$。`strict_witness_is_partition_matching` 把该匹配与两条链 $a<c$、$b<u<d$ 逐边对应。`minimum_chain_count` 验证最少两条链，而覆盖边匹配给出的减法结果为三。 |

独立枚举核对了四点例的全部 16 个子集和 15 个集合划分，以及五点例的全部 52 个集合划分、9 个覆盖边匹配和 27 个严格比较匹配。一般的链高、宽度和匹配转链分割复用已验收模块。[Mirsky 定理](../Mirsky/HeightPartitions.lean) · [Dilworth 定理](../Dilworth/WidthPartitions.lean) · [匹配与链划分](../Matchings/PathPartitions.lean)
