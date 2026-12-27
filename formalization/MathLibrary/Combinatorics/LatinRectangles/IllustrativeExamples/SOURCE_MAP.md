# 拉丁矩形的两个随文例

本批对应教材 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的例 1.1 和例 1.2。章文件与教材独立验收结果树、本地 `origin/main` 的原字节一致。索引分别记录两个随文例的标题、原文行区间和两级 SHA-256。[教材第一章](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/01_latin_rectangles_and_completion.md) · [来源索引](SOURCE_INDEX.jsonl)

例 1.1 复用[指定格补全模块](../PrescribedEntry/Completion.lean)中的四列候选与两项冲突。先在首列选 `2` 后，`cyclic_third_row_of_first_entry` 按第四列、第三列、第二列的顺序证明其余项被迫为 `1,0,3`，即续行为 `(2,3,0,1)`。`cyclic_four_completion_data` 核对矩形原两行、完整方的拉丁性质和第四行 `(3,0,1,2)`，还核对添入第三行后逐列只余对应的第四行符号。

例 1.2 复用[部分拉丁方定义](../BoundaryExamples/Completion.lean)。`diagonal_partial_square` 保留左上格 `0`、右下格 `1` 和另两格空白。`diagonal_partial_square_locally_latin` 验证已填的行、列均无重复。若有完整拉丁方，第一行要求右上格为 `1`，最后一列要求同一格为 `0`。`diagonal_partial_square_cannot_complete` 用该冲突排除补全。

原样教材快照的 Math Workspace `prepare`、`lean verify` 和 `lean coverage` 检测到零个原生稳定锚点。复核使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。从 Lake 根使用已编译模块运行下面的源码和公理重放。[项目复核流程](../../../../README.md)

```sh
python3 verify_sources.py --index MathLibrary/Combinatorics/LatinRectangles/IllustrativeExamples/SOURCE_INDEX.jsonl
```
