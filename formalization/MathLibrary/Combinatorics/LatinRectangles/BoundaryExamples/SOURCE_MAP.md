# 拉丁方补全的两个边界例

本批对应教材 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的习题 1.1、1.4 及配对题解。正文、题解与教材独立验收结果树及本地 `origin/main` 的原字节一致。[教材第一章](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/01_latin_rectangles_and_completion.md) · [配对题解](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/SOLUTIONS.md#第一章) · [来源索引](SOURCE_INDEX.jsonl)

`one_missing_row_candidate_degrees` 将已证候选度数专门化为 1。因此每列缺一个符号，每个符号也只在一列缺失。`one_missing_row_candidate_iff_last_entry` 用列双射把某列的缺项识别为补全后的末行值。`one_missing_row_unique_completion` 复用[一般补全定理](../Completion.lean)给出存在性，再逐列证明末行一致。阶写成 `r+1`，所以包含 `r=0` 的一阶情形。

对给定的两行 `(0,1,2)`、`(2,0,1)`，`order_three_missing_row_example` 核对三列缺项依次为 `1,2,0`，并以[已有三阶拉丁方](../SmallOrders/Counts.lean)给出保留原行的补全。

`partial_obstruction` 用可空格值表示教材的三处填写。`partial_obstruction_locally_latin` 核对各行、各列的已填符号互异。`partial_obstruction_cannot_complete` 证明第零行第二列只能填 `2`，这与第一行同列已填的 `2` 冲突。删去第一行第二列的项后，`erased_partial_obstruction_completes` 验证教材给出的三行 `(0,1,2),(1,2,0),(2,0,1)` 保留其余两处填项并满足拉丁方条件。

原样教材快照的 Math Workspace `prepare`、`lean verify` 和 `lean coverage` 检测到零个原生稳定锚点。索引使用固定修订、题解标识、原行区间、整文件和区间 SHA-256。复核使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。从 Lake 根使用已编译模块运行下面的源码和公理重放。[项目复核流程](../../../../README.md)

```sh
python3 verify_sources.py --index MathLibrary/Combinatorics/LatinRectangles/BoundaryExamples/SOURCE_INDEX.jsonl
```
