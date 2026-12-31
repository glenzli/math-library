# 《抽象代数》练习 36.4 的三维二元仿射块

[题面](../../../books/abstract-algebra/36_permutation_blocks_and_affine_primitivity.md)为第 65–69 行，[完整配答](../../../books/abstract-algebra/SOLUTIONS.md)为第 1186–1190 行，均与教材修订 `9db9550e27a56c9a6cf7dd10f2c42fc7f3c605bf` 的同一区间逐字一致。[锚点](../../source-anchors/book-abstract-algebra/36-affine-ternary-blocks.md)与[来源索引](../../source-anchors/book-abstract-algebra/affine-ternary-blocks-source-index.jsonl)记录题答与 Lean 声明的对应。当前第 43 行背景段落补明有限维空间非零。本题使用实际三维二元空间。

在 `Fin 3 → ZMod 2` 上使用实际仿射自同构群。受限群由线性部分落在前两坐标交换生成子群的全部仿射等价组成。第三坐标轴具有两个点，其四个陪集是前两坐标的纤维。每个受限仿射变换将任一纤维送到另一纤维。

对全线性群，把任意两个非零向量分别延拓成基，构造把一个向量送到另一个的线性等价，得到只有平凡不变子空间。对两对有序异点应用同样的非零差向量输运，再指定一个点的像，得到实际全仿射群的双传递作用和本原性。

| 题面与配答结论 | Lean 声明 |
| --- | --- |
| 前两坐标交换，第三坐标轴为指定二点非平凡块 | `coordinateSwap_spec`、`originAxis_points`、`originAxis_nontrivial_block` |
| 四个二点纤维及其不变分割 | `fiber_eq_pair`、`affine_image_fiber`、`frontFibers_card`、`frontFibers_blockSystem` |
| 全线性群的非零向量输运与不变子空间结论 | `full_linear_moves_nonzero`、`full_linear_invariant_subspace` |
| 全仿射群的本原性 | `full_affine_moves_pairs`、`full_affine_preprimitive` |

[Lean 模块](AffineTernaryBlocks.lean)使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 通过严格隔离编译。独立回放覆盖 9 个类型样例及 45 条声明，其中本模块 28 条、Mathlib 支撑 17 条。传递公理为 `propext`、`Classical.choice`、`Quot.sound`。
