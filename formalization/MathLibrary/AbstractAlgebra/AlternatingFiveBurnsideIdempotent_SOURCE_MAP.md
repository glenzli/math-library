# 《抽象代数》练习 35.3 的 $A_5$ 整幂等元

[题面](../../../books/abstract-algebra/35_burnside_rational_idempotents_and_integral_units.md)为第 80–84 行，[完整配答](../../../books/abstract-algebra/SOLUTIONS.md)为第 1135–1139 行，固定于教材修订 `6f4b415d6c45dd7d20e41ce8e4eee7ab393280f4`。[锚点](../../source-anchors/book-abstract-algebra/35-alternating-five-idempotent.md)及[来源索引](../../source-anchors/book-abstract-algebra/alternating-five-idempotent-source-index.jsonl)连接这两个区间和 Lean 声明。

实际群为 `alternatingGroup (Fin 5)`。已验收的 `alternating_five_perfect` 使用 Mathlib 的五元交错群单性与平凡中心，得到原题引用的非交换单性在五个字母上的推论。由于任何真子群的完美残余仍包含于该子群，全群类只出现在全群的残余处。定理 35.2 对全群完美共轭类的单点集合给出整幂等元。

| 原题与配答结论 | Lean 声明 |
| --- | --- |
| 全群标记为一，每个真子群标记为零 | `mark_top_idempotent` |
| 该标记族来自原始整幂等元 | `top_idempotent_primitive` |
| 标记单射给出的唯一性 | `exists_unique_top_supported_primitive` |

[Lean 模块](AlternatingFiveBurnsideIdempotent.lean)使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。冻结源码直接通过隔离严格编译。独立回放涵盖 5 个类型样例、6 条新公开声明、6 条既有声明和 5 条 Mathlib 支撑声明。传递公理为 `propext`、`Classical.choice`、`Quot.sound`。模块可导入后，可用下列命令核对来源索引。

```sh
cd formalization
python3 verify_sources.py --index source-anchors/book-abstract-algebra/alternating-five-idempotent-source-index.jsonl
```
