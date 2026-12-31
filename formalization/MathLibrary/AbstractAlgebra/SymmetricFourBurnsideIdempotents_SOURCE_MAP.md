# 《抽象代数》练习 35.1 的四元对称群整幂等元

[题面](../../../books/abstract-algebra/35_burnside_rational_idempotents_and_integral_units.md)为第 68–72 行，[完整配答](../../../books/abstract-algebra/SOLUTIONS.md)为第 1118–1127 行，固定于教材修订 `6f4b415d6c45dd7d20e41ce8e4eee7ab393280f4`。[锚点](../../source-anchors/book-abstract-algebra/35-symmetric-four-idempotents.md)与[来源索引](../../source-anchors/book-abstract-algebra/symmetric-four-idempotents-source-index.jsonl)连接这两个区间和 Lean 声明。

实际群为 `Equiv.Perm (Fin 4)`。Mathlib 的符号核与循环类型刻画分别给出配答的交错群和 Klein 四元群。实际正规链的逐层循环商使 $S_4$ 可解。其子群继承可解性，于是每个子群的完美残余都平凡。定理 35.2 的可解群推论给出整 Burnside 环的两个相异幂等元。

| 原题与配答结论 | Lean 声明 |
| --- | --- |
| 实际 $V_4$ 含阶二子群，各相邻项正规，商群循环且阶为 $2,2,3,2$ | `exists_order_two_step`、`subgroup_chain_normal`、`subgroup_chain_quotients` |
| 实际 $S_4$ 可解，各子群完美残余平凡，唯一完美子群为平凡群 | `symmetric_four_solvable`、`symmetric_four_subgroup_residual`、`symmetric_four_perfect_subgroup` |
| 整 Burnside 环的幂等元恰好是相异的零与一 | `symmetric_four_idempotents` |
| 由四循环生成的阶四循环子群有自己的标记坐标，幂等元在该处与平凡子群处标记相等 | `cyclic_four_card`、`cyclic_four_class_and_residual`、`cyclic_four_idempotent_mark` |

[Lean 模块](SymmetricFourBurnsideIdempotents.lean)的冻结源码通过 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下的隔离严格编译。独立回放覆盖 8 个类型样例及 31 条声明，其中 14 条为本模块公开声明、5 条为本书既有声明、12 条为 Mathlib 支撑声明。传递公理为 `propext`、`Classical.choice`、`Quot.sound`。

模块可导入后，可用下列命令核对来源索引。

```sh
cd formalization
python3 verify_sources.py --index source-anchors/book-abstract-algebra/symmetric-four-idempotents-source-index.jsonl
```
