# 交替三圈与布尔格的维数

本模块核对《序集与格》第三十四章练习 2、5 及其配对题解。索引记录已发布快照 `32a22174cab00dc9d23eec24a82458d6df21a84c` 的整份文件和对应区段的 SHA-256。两份源文件均无原生 Math Workspace 锚点，题目与题解通过原有 Markdown Book 标识配对。[教材第三十四章](../../../../../books/ordered-sets-and-lattices/34_order_dimension_critical_pairs_and_alternating_cycles.md) · [配对题解](../../../../../books/ordered-sets-and-lattices/SOLUTIONS.md#第三十四章)

| 教材区段 | Lean 对应 |
| --- | --- |
| 练习 2，第 57–61 行。题解第 1583–1587 行。 | `two_requests_at_a_time` 验证扩张 $c<b<a$、$a<c<b$、$b<a<c$ 各自翻转的两项。`three_equal_links` 依题解的顺序连接三项，三条弱比较均由等式成立。`no_common_reversal` 由交替圈判据排除同时翻转三项，`no_cycle_with_strict_links` 验证严格连接会漏掉此例。 |
| 练习 5，第 75–79 行。题解第 1601–1605 行。 | `indicator_embedding` 把子集嵌入两元链的乘积，`boolean_upper_bound` 构造 $n$ 份扩张。对 $n\ge3$，`standard_embedding` 用单点集和补单点集诱导标准例，`standard_lower_bound` 把任一实现族限制到该标准例。$n=2$ 时，`two_singleton_complements` 和 `two_point_lower_bound` 分别给出重合与不可比下界。$n=1$ 时，`one_point_chain` 核对包含序是一条链。`boolean_lattice_dimension` 给出任意非空有限地集上的最小正实现族大小。 |

独立有限枚举核对了三点反链的全部六种排序，以及地集有一、二、三点时布尔格的所有线性扩张。链乘积实现族、标准例下界与交替圈判据分别复用已有模块。[链乘积](../ChainProducts/RankEmbeddings.lean) · [标准例](../StandardExamples/StandardExample.lean) · [交替圈](../AlternatingCycles/Reversibility.lean)
