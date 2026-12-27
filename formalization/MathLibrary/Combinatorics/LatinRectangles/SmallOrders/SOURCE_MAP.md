# 小阶拉丁方的确切计数

本批对应教材 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中的两道计数习题及配对题解。索引保留原标识、行区间、整文件和区间 SHA-256。[教材第一章](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/01_latin_rectangles_and_completion.md) · [配对题解](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/SOLUTIONS.md#第一章) · [来源索引](SOURCE_INDEX.jsonl)

三阶计数用 `order_three_derangement_cases` 核对固定首行 `(0, 1, 2)` 后，每条后续行只能为 `(1, 2, 0)` 或 `(2, 0, 1)`。列内不能重复使两行必须不同，两个顺序都逐格满足拉丁条件。`order_three_standard_square_bijective` 把这两种方与布尔类型建立双射。

符号置换及其逆给出 `fixed_row_relabel_equiv`，所以任一首行排列对应的方都恰有两个。`squares_equiv_row_permutation_prod` 用首行排列和规范化后的方唯一表示任意方。`order_three_latin_squares_count` 由此得到总数 `3! × 2 = 12`，行与列的位置始终带原标签。

四阶计数先核对前两列都只余 `{2, 3}`、后两列都只余 `{0, 1}`。`paired_order_four_row_bijective` 给出两对候选的独立次序与合法第三行的双射。`paired_order_four_read_third_row_bijective` 调用[已证的指定续行补全](../Completion.lean) 得到存在性，再用列双射推出第四行唯一。因此第三行与整方补全的数目均为 4。具体续行 `(2, 3, 0, 1)` 及末行 `(3, 2, 1, 0)` 也逐格核对。

原样教材快照的 Math Workspace `prepare`、`lean verify` 和 `lean coverage` 得到零个原生稳定锚点。复核使用 Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 及已释放的拉丁矩形补全和正交阵列模块。编译产物可用时，从 Lake 根运行下面的源码和公理重放。[复核流程](../../../../README.md)

```sh
python3 verify_sources.py --index MathLibrary/Combinatorics/LatinRectangles/SmallOrders/SOURCE_INDEX.jsonl
```
