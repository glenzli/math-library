# 三阶正交阵列的直线

本批对应教材 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的习题 2.4、2.5 及配对题解。正文、题解的原字节与教材独立验收结果树及本地 `origin/main` 一致。[教材第二章](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/02_orthogonality_and_orthogonal_arrays.md) · [配对题解](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/SOLUTIONS.md#第二章) · [来源索引](SOURCE_INDEX.jsonl)

`full_array` 使用 `ZMod 3 × ZMod 3` 作为点，四列依次为 `x, y, L₁, L₂`。`full_array_is_orthogonal` 对两种斜率复用有限域的拉丁性质与配对双射，再应用阵列对应。`reduced_array` 通过单射列映射保留前三列，因此任意两异列仍给出有序符号对的双射。`reduced_array_source_points` 核对两个点的缩减列值为 `(0,0,0)` 和 `(1,1,2)`，所以没有一条缩减阵列的直线同时包含两点。它们在删去的 `L₂` 列上同取 `0`。

完整阵列由[已冻结的仿射关联构造](../AffineIncidence/FromArray.lean)给出三阶仿射平面。`worked_line_unique` 识别过 `(0,1)` 和 `(2,0)` 的唯一实际直线 `L₂=1`。`worked_line_points` 核对其三个点为 `(0,1),(1,2),(2,0)`。`worked_line_disjoint_iff` 复用异列唯一交点和同列异值不交这两个事实，给出恰好两条不交线 `L₂=0, L₂=2`。

`full_array_line_counts` 用列与符号到实际行子集的单射和满射证明全平面有 `4×3=12` 条不同直线。固定一点后，每列的值给经过该点的唯一对应线，由此得到有 `4` 条直线经过任意指定点。

原样教材快照的 Math Workspace `prepare`、`lean verify` 和 `lean coverage` 检测到零个原生稳定锚点。索引使用固定修订、原文和题解标识以及两级 SHA-256。复核使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。从 Lake 根使用已编译模块运行下面的源码和公理重放。[项目复核流程](../../../../README.md)

```sh
python3 verify_sources.py --index MathLibrary/Combinatorics/LatinSquares/OrderThree/SOURCE_INDEX.jsonl
```
