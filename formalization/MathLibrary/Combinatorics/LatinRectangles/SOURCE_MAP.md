# 拉丁矩形补全的 Lean 来源

教材固定在 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`。来源索引记录引理 1.1 和定理 1.2 的原文标题、行区间、整文件和区间 SHA-256。[教材第一章](../../../../books/msc-05-latin-squares-and-orthogonal-arrays/01_latin_rectangles_and_completion.md)

| 原文对象 | Lean 对应 |
| --- | --- |
| 引理 1.1，正则二部图的匹配 | `regular_bipartite_perfect_matching` 对两侧等势且具有同一正度数的有限二部关系，构造一个受关系约束的左右双射。 |
| 定理 1.2，拉丁矩形补全 | `candidate_degrees` 给出左右两侧的度数，`exists_latin_rectangle_next_row` 由匹配给出合法续行。`latin_rectangle_completion` 给出拉丁方和每个原位置的值相等。 |

教材给出引理 1.1 的交替路证明。Lean 对任意左顶点集双计数其关联边，用正度数消去得到 Hall 条件，再调用 Mathlib 的 `Fintype.all_card_le_filter_rel_iff_exists_injective`。两侧的基数相等，因此单射同时覆盖右侧。

矩形用 `Fin r → Fin n → Fin n` 表示。每行是双射，每列对已有行单射。列中已用符号的像有 `r` 个元素。固定符号后，各行中它所在的列也两两不同，因此候选关系的左右度数均为 `n - r`。续行使用 `Fin.snoc` 保存原有行，并由新行的双射检查行条件。候选条件排除了新行与原有行的列内冲突。`candidate_snoc_iff` 写出删去新选边后的候选关系，`latin_rectangle_completion_with_next_row` 证明任意指定的完整合法续行都能保留到补全。

补全按缺行数强归纳，终点是满行矩形。此时每列是有限集上的单射自映射，因而是双射。`r = 0` 时候选条件对所有列和符号成立。`r = n` 时直接使用输入矩形。结论中的 `Fin.castLE` 保留原行的数值下标，列号同样保留。

拉丁方复用已释放的 [`LatinSquares.IsLatinSquare`](../LatinSquares/OrthogonalArrays.lean)。其 Work Result 为 `laplace-formal-s1-orthogonal-arrays-20261228`，结果树为 `08a97a35938f49ca0c899be534040108c14e14d8`。验证按该结果树的原字节编译依赖。教材快照有零个原生 `h-*` 锚点，隔离 Math Workspace 项目数为零。来源对应按 Git 双哈希和声明签名复核，工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。[复核流程](../../../README.md)
