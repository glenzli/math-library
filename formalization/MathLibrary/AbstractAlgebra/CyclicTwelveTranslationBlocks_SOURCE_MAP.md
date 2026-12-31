# 《抽象代数》练习 36.1 的十二阶循环群平移块

[题面](../../../books/abstract-algebra/36_permutation_blocks_and_affine_primitivity.md)为第 47–51 行，[完整配答](../../../books/abstract-algebra/SOLUTIONS.md)为第 1168–1172 行。所用定理 36.1 为同一章第 13–23 行。三个区间固定于教材修订 `52b0bbc0275ff8c194b72930608e34a68b2c4826`。[锚点](../../source-anchors/book-abstract-algebra/36-cyclic-twelve-translation-blocks.md)和[来源索引](../../source-anchors/book-abstract-algebra/cyclic-twelve-translation-blocks-source-index.jsonl)连接原书题答与 Lean 声明。

实际作用为 `ZMod 12` 在自身上的正则加法平移。Mathlib 的 `MulAction.block_stabilizerOrderIso` 实现定理 36.1 的序同构。本模块使用其加法作用接口，确定含零块为加法子群。沿整数投影拉回子群，生成元整除 12，故每个块由 $12/d$ 生成，且块的基数是 $d$。四点块的全体平移是 $\{0,3,6,9\}$、$\{1,4,7,10\}$、$\{2,5,8,11\}$，分别由三个模三余数刻画。

| 题面与配答结论 | Lean 声明 |
| --- | --- |
| 点稳定子平凡，含零块恰为加法子群 | `origin_stabilizer`、`origin_block_iff_addSubgroup` |
| 六种含零块的生成元与相应基数 | `blockOfSize`、`blockSizes`、`blockOfSize_ncard`、`origin_blocks` |
| 四点块及其全部平移是三组模三余数类 | `residueParts_mem`、`fourPointBlock_eq`、`fourPoint_translate_family` |
| 三组构成平移下的不变分割 | `residueParts_blockSystem`、`residueParts_invariant` |

[Lean 模块](CyclicTwelveTranslationBlocks.lean)在 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下通过隔离严格编译。独立回放涵盖 8 个类型样例和 29 条声明，其中本模块 14 条、Mathlib 支撑 15 条。传递公理为 `propext`、`Classical.choice`、`Quot.sound`。

模块可导入后，可用下列命令核对来源索引。

```sh
cd formalization
python3 verify_sources.py --index source-anchors/book-abstract-algebra/cyclic-twelve-translation-blocks-source-index.jsonl
```
