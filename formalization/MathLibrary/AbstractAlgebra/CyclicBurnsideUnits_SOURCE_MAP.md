# 《抽象代数》第 35 章两个循环群的 Burnside 环单位

[练习 35.4](../../../books/abstract-algebra/35_burnside_rational_idempotents_and_integral_units.md) 位于第 86–90 行，配答位于 [SOLUTIONS.md](../../../books/abstract-algebra/SOLUTIONS.md) 第 1141–1149 行。教材修订为 `6f4b415d6c45dd7d20e41ce8e4eee7ab393280f4`。完整题答的字节区间和哈希见[来源索引](../../source-anchors/book-abstract-algebra/cyclic-burnside-units-source-index.jsonl)。

| 原书结论 | Lean 对应 |
| --- | --- |
| 实际 $C_{81}$ 恰有两个整 Burnside 环单位，由 $-1$ 生成 | `c81Units`、`c81_unit_count`、`c81_unit_cases`、`c81_unit_generators` |
| 实际 $C_{16}$ 恰有四个单位，由 $-1,b$ 生成 | `c16Units`、`c16_unit_count`、`c16_unit_cases`、`c16_unit_generators` |
| 两个生成元不同且均为二阶，四个乘积互异 | `c16_generators_distinct`、`c16_generator_orders` 和 `c16Units` 的单射 |
| $H_3$ 是唯一阶八子群，$b=[G/G]-[G/H_3]$ | `order_eight_subgroup_iff`、`mark_b16`、`b16_orbit_difference` |

两个实际循环群分别为 `Multiplicative (ZMod 81)` 和 `Multiplicative (ZMod 16)`。通过整标记环与实际陪集轨道坐标的对应，接入练习 34.2 的相邻差判据。实际环单位的标记为 $\pm1$。在 $C_{81}$，模 $81,27,9,3$ 的四个相邻差都为零。在 $C_{16}$，模 $16,8,4$ 的前三个差为零。乘以 $-1$ 翻转全部符号，乘以实际轨道差 $b$ 只翻转真子群处的符号，因而得到四个互异的乘积。

[Lean 模块](CyclicBurnsideUnits.lean)在 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下通过隔离单目标严格编译与独立回放。回放核对 8 个类型样例、22 条新公开声明、9 条既有声明和 8 条 Mathlib 支撑声明。传递公理为 `propext`、`Classical.choice`、`Quot.sound`。

模块在固定工具链下可导入后，可重放[锚点](../../source-anchors/book-abstract-algebra/35-cyclic-burnside-units.md)与题答对应的来源记录。

```sh
cd formalization
python3 verify_sources.py --index source-anchors/book-abstract-algebra/cyclic-burnside-units-source-index.jsonl
```
