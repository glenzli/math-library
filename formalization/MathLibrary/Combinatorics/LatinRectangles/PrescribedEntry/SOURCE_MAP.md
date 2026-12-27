# 拉丁矩形的指定下一格

来源为教材 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的习题 1.5 和配对题解。索引保留原习题与题解标识、各自的原文行区间、整文件和区间 SHA-256。[教材第一章](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/01_latin_rectangles_and_completion.md) · [配对题解](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/SOLUTIONS.md#第一章) · [本批来源索引](SOURCE_INDEX.jsonl)

`regular_bipartite_matching_decomposition` 对两侧等势且具有同一度数 `d` 的有限二部关系构造 `Fin d` 标记的完美匹配族。每个匹配只使用原关系的边，每条原边恰属于一个匹配。度数为零时，候选列表为空。度数为正时，使用已证的正则二部匹配定理求出一个完美匹配。在列侧删去该列的匹配符号，在符号侧删去该符号的唯一匹配列，两侧度数都恰减一。归纳分解剩余关系，得到原关系的分解。

`latin_rectangle_completion_with_prescribed_entry` 对 `r < n` 的拉丁矩形使用其候选关系和 `d = n - r`。指定符号在该列未出现时，取包含相应候选边的匹配作为下一行，再调用[已证补全定理](../Completion.lean) 保留所有原行及这条下一行。结论给出完整拉丁方和指定格的等式，行号仍按原下标。

`cyclic_two_row_rectangle_candidates` 核对四阶例中以 `(0, 1, 2, 3)`、`(1, 2, 3, 0)` 为前两行时的四个候选列表。`cyclic_two_row_rectangle_incompatible_entries` 核对首列的 `2`、第二列的 `0` 各是合法候选，列和符号分别不同。若同时采用，第四列只能填 `1`。第三列的候选 `0` 和 `1` 都已用过，故不存在同时含两条边的合法下一行。

原样教材快照的 Math Workspace `prepare`、`lean verify` 和 `lean coverage` 检测到零个原生稳定锚点。来源索引使用固定修订、两级哈希和 Markdown Book 已有标识定位。复核使用 Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 和已释放的拉丁矩形补全模块，后者的结果树为 `40fb24943c3ac270966551bd9ed098e33f0d245b`。编译产物可用时，从 Lake 根运行下面的源码与公理重放。[项目复核流程](../../../../README.md)

```sh
python3 verify_sources.py --index MathLibrary/Combinatorics/LatinRectangles/PrescribedEntry/SOURCE_INDEX.jsonl
```
