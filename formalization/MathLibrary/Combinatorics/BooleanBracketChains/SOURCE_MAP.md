# 布尔字串的栈配对与对称饱和链

本模块核对《序集与格》第 59 章第 7–23 行。教材固定在 Git 修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`，与已发布字节和原独审结果树一致。索引保留原文的文件和行段 SHA-256。该章节没有 Math Workspace 原生对象锚点。 [教材原文](../../../../books/ordered-sets-and-lattices/59_boolean_bracket_matching_and_explicit_symmetric_chains.md)

| 原文 | Lean 核验 |
| --- | --- |
| 逐位读字串的实际栈算法（第 7 行） | 用 `Fin n` 的升序位置标记字串，Lean 位置 $i$ 对应教材位置 $i+1$。`step` 遇零压栈，遇一时弹出栈顶并记有序对，空栈时记未配的一。`scan` 从空状态左折叠。 |
| 引理 59.1（第 9–13 行） | `scan_reduces` 由实际扫描得到相邻消去，`Reduces.run_eq` 证明每次消去恰移去实际扫描的一对。`Reduces.nested_or_disjoint`、`Reduces.internal_pair` 证明配对区间严格嵌套或不交，以及内部位置都在区间里配妥。`scan_unmatched_ones_before_zeros` 从剩余字串直接得到未配位顺序。 |
| 命题 59.1（第 17–23 行） | `matches_iff_candidate` 证明同一实际记录的全部字串恰为游标候选。重放保留配对位，通过同一串相邻消去将剩余字串化为先一后零，再由扫描等式得到原记录。 |
| 布尔格的对称饱和分链及恢复 | `symmetric_saturated_fibers` 给出链序、相邻游标的一步覆盖和端点秩和。`partition_by_matching_records` 证明每个字串恰属于一个实际记录的链。`candidate_cursor_injective` 排除重复游标。`reconstruct_input` 只用记录和未配一的个数恢复输入。 |

链的秩直接计数字串的一。每次实际消去删去两个位置和一个一，故有 $p$ 个配对时，第 $k$ 个游标的秩为 $p+k$。一步覆盖复用 Mathlib 对乘积序的逐坐标覆盖判据。
