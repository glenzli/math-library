# 标准例的偏序维数与最长链

本模块对应《序集与格》第三十四章例 34.3 的第 47 行。来源固定在已发布 Git 修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`，索引保存整章及该行的 SHA-256。快照的 Math Workspace 原生锚点数为零。[教材第三十四章](../../../../../books/ordered-sets-and-lattices/34_order_dimension_critical_pairs_and_alternating_cycles.md)

| 教材断言 | Lean 对应 |
| --- | --- |
| 两层各有 $n$ 点，只有 $a_i<b_j$ 且 $i\ne j$ 时有严格比较 | `Vertex n` 的两个构造各自带有一个 `Fin n` 指标。`strict_comparison` 列出原偏序的全部严格比较，`vertex_card` 核对地集大小。 |
| 每个对角对都临界，任意两个不同的对角对形成交替二圈 | `diagonal_critical` 使用下点没有严格前驱、上点没有严格后继。`diagonals_alternate` 给出两条跨指标比较。 |
| 任何实现族至少有 $n$ 份扩张 | `single_diagonal_reversal` 证明同时翻转两对将迫使同一扩张保留其中一对的正序。`realizer_card_lower_bound` 为每个对角指标选取一份翻转它的扩张，证明所选扩张各不相同。 |
| 教材的 $n$ 份扩张形成实现族 | `rank` 依次安排其余下点、$b_i$、$a_i$、其余上点。两个外块内部按指标递增。`rank_four_blocks` 给出四块的严格顺序，`extension_realizes` 对所有点对验证关系的交恰为原偏序。 |
| 维数恰为 $n$，最长链恰有两点 | `dimension_exact` 在正整数范围证明实现族最小大小。`height_two` 证明任意链每层至多取一点，并给出真实的二点链。 |

线性扩张、实现族与临界对复用既有定义。有限检查穷尽了 $n=2,3$ 的线性扩张，并核对四块排序的交、翻转上限和最长链。[实现族与临界对](../CriticalPairs/Realizers.lean)
