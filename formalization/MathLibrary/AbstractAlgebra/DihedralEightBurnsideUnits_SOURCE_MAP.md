# 《抽象代数》练习 35.5 的八阶二面体群 Burnside 单位

[题面](../../../books/abstract-algebra/35_burnside_rational_idempotents_and_integral_units.md)为第 92–96 行，[完整配答](../../../books/abstract-algebra/SOLUTIONS.md)为第 1151–1164 行。[同余式 (34.5) 与上下文](../../../books/abstract-algebra/34_burnside_ring_marks_and_integral_stabilizer_inversion.md)为第 62–87 行。三处区间固定于教材修订 `f0feb735f016b9f4192d8b1b3b933b55779e6e5b`。[锚点](../../source-anchors/book-abstract-algebra/35-dihedral-eight-units.md)和[来源索引](../../source-anchors/book-abstract-algebra/dihedral-eight-units-source-index.jsonl)记录教材对象与 Lean 声明的对应。

$D_8$ 使用实际的 `DihedralGroup 4`。对每个子群共轭类代表和每个实际陪集作用核验固定点计数，得到完整的八阶标记矩阵。轨道系数的整数线性方程给出原书的七条同余。对符号标记，第一条同余先模四推出平凡子群与中心子群的符号相同，再将模八条件化为四符号和模四为零。第二条同余给出另一组四符号的乘积约束，五条模二条件在整数单位上自动成立。

| 原题与配答结论 | Lean 声明 |
| --- | --- |
| 八个实际子群共轭类与教材符号对应，实际陪集固定点实现标记表 | `subgroupClasses`、`representative_labels`、`mark_matrix_of_d8` |
| 七条同余精确刻画整数标记，并在符号上等价于三条指定的乘积约束 | `integral_mark_congruences_d8`、`congruences_on_signs` |
| 合法的符号族各自唯一对应单位，指定的五个符号唯一决定其余三个 | `unit_marks_criterion`、`extendSigns_products`、`signs_determined_by_free`、`unitsEquivFreeSigns` |
| 实际单位群阶为 32，同构于五个二阶循环群的直积 | `d8_unit_count`、`d8UnitsEquiv` |

[Lean 模块](DihedralEightBurnsideUnits.lean)通过 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 的隔离严格编译。独立回放覆盖 7 个类型样例和 33 条声明，其中本模块 18 条、本书既有 7 条、Mathlib 支撑 8 条。传递公理为 `propext`、`Classical.choice`、`Quot.sound`。

模块可导入后，可用下列命令核对来源索引。

```sh
cd formalization
python3 verify_sources.py --index source-anchors/book-abstract-algebra/dihedral-eight-units-source-index.jsonl
```
