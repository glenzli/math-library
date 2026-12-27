# 有限域斜率拉丁方的 Lean 来源

采用教材 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`。来源索引记录原文行区间、整文件和区间 SHA-256，并用已有习题和题解标识关联配对。[教材第二章](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/02_orthogonality_and_orthogonal_arrays.md) · [本批来源索引](SOURCE_INDEX.jsonl)

| 原文对象 | Lean 对应 |
| --- | --- |
| 定理 2.3，有限域构造 | `slope_square` 定义格值，`unit_slope_square_is_latin` 分别核对固定行和固定列的双射。`slope_pair_equiv` 给出两斜率不同时的显式逆 `x = (u - v) * (a - b)⁻¹`、`y = u - a * x`，并验证两个方向的复合。 |
| 定理 2.3，计数和达界 | `nonzero_slope_family` 用全部非零元素索引。`nonzero_slope_family_injective` 在格 `(1, 0)` 区分各方。`nonzero_slopes_mutually_orthogonal` 证明拉丁性质与两两正交。`finite_field_slope_family_maximum` 计出 `q - 1` 个方，引用命题 2.2 的 `mutually_orthogonal_card_le` 证明任意方族的上界。 |
| 例 2.1，模 3 的两个方 | `zmod_three_slope_tables` 逐格核对两张表。`zmod_three_pair_two_one` 用配对等价给出 `(2, 1)` 的唯一逆像 `(2, 0)`。`zmod_three_family_card_le_two` 证明阶 3 的方族至多有两个方。 |
| 模 4 的对比 | `zmod_four_unit_slopes_fail_orthogonality` 证明斜率 1 与 3 给拉丁方，斜率差为非单位，并用格 `(0, 0)` 与 `(2, 2)` 给出配对不正交的反例。 |
| 习题 2.1 和配对题解 | `zmod_five_slopes_two_three` 证明斜率 2 与 3 给正交拉丁方，符号对 `(4, 1)` 恰来自格 `(2, 0)`。`zmod_five_shifted_pair_omits_zero` 核对把第二个方改成第一个方加 1 后，符号对 `(0, 0)` 缺失。 |

记号 `Nat.card` 给出教材所用的有限基数。域的非平凡性保证基数至少为 2，满足 [正交阵列模块](../OrthogonalArrays.lean) 的上界假设。平移和单位左乘分别复用 Mathlib 的 `Equiv.addLeft`、`Equiv.addRight`、`Units.mulLeft`。

对原样教材快照运行 Math Workspace 的 `prepare`、`lean verify` 和 `lean coverage` 得到零个原生稳定锚点。原文对象以固定修订、原文标题或题目标识和两级 SHA-256 定位。用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 在隔离 Lake 根编译依赖及本模块。编译产物可用时，从 Lake 根运行下面的源码和公理重放。[项目复核流程](../../../../README.md)

```sh
python3 verify_sources.py --index MathLibrary/Combinatorics/LatinSquares/AffineConstructions/SOURCE_INDEX.jsonl
```
