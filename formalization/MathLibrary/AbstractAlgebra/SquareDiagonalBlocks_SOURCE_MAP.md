# 《抽象代数》练习 36.2 的正方形对角块

[题面](../../../books/abstract-algebra/36_permutation_blocks_and_affine_primitivity.md)为第 53–57 行，[完整配答](../../../books/abstract-algebra/SOLUTIONS.md)为第 1174–1178 行。块的定义与大小整除结论在同章第 7–11 行。三个区间固定于教材修订 `9db9550e27a56c9a6cf7dd10f2c42fc7f3c605bf`。[锚点](../../source-anchors/book-abstract-algebra/36-square-diagonal-blocks.md)及[来源索引](../../source-anchors/book-abstract-algebra/square-diagonal-blocks-source-index.jsonl)连接题答与 Lean 声明。

实际正方形对称群是 `DihedralGroup 4`，顶点沿一周编号为 `ZMod 4`。旋转 $r_i$ 作用为 $x\mapsto i+x$，反射 $sr_i$ 作用为 $x\mapsto-i-x$。此作用忠实且传递。Mathlib 的块大小整除定理给出非平凡块恰有两个点。九十度旋转把两组含零的相邻点对送到相交且不同的两点集。两条对角线由对称互换或保持，轨道大小为二，故集合稳定子的阶为四。

| 题面与配答结论 | Lean 声明 |
| --- | --- |
| 实际作用有八个对称，每个含零非平凡块有两个顶点 | `square_action_faithful`、`square_group_card`、`nontrivial_block_card` |
| 相邻点对的九十度旋转像及块条件的失败 | `adjacent_rotation_images`、`adjacent_pairs_not_blocks` |
| 唯一含零非平凡块为对角点对 | `diagonal_isBlock`、`nontrivial_origin_blocks` |
| 对角线轨道及四阶集合稳定子 | `diagonal_orbit`、`diagonal_setwise_stabilizer_card` |

[Lean 模块](SquareDiagonalBlocks.lean)通过 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 的隔离严格编译。独立回放涵盖 7 个类型样例和 31 条声明，其中本模块 15 条、Mathlib 支撑 16 条。传递公理为 `propext`、`Classical.choice`、`Quot.sound`。

模块可导入后，可用下列命令核对来源索引。

```sh
cd formalization
python3 verify_sources.py --index source-anchors/book-abstract-algebra/square-diagonal-blocks-source-index.jsonl
```
