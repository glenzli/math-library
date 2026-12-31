# 《抽象代数》第 35 章整 Burnside 环的幂等元

[原书定理 35.2](../../../books/abstract-algebra/35_burnside_rational_idempotents_and_integral_units.md) 的陈述与证明位于第 15–28 行。固定教材版本为 `6f4b415d6c45dd7d20e41ce8e4eee7ab393280f4`。完整来源哈希、公理和[稳定锚点](../../source-anchors/book-abstract-algebra/35-integral-burnside-idempotents.md)见[来源索引](../../source-anchors/book-abstract-algebra/integral-burnside-idempotents-source-index.jsonl)。

| 原书结论 | Lean 对应 |
| --- | --- |
| 整 Burnside 环与实际有限作用 | `integralMarks`、`orbitCoordinates`、`of_action_cosets`、`of_action_prod`。整轨道坐标给出加法等价，实际左陪集作用给出各基向量，有限作用的笛卡尔积给出逐标记乘法。 |
| 幂等元与完美子群共轭类的任意子集一一对应 | `idempotentEquiv` 和 `mark_of_perfect_classes`。素数阶正规商下的固定点同余及有限子群阶下降给出必要性。对正规化子商每个元素的循环提升应用引理 35.1，并用定理 34.1 得到充分性。 |
| 正交乘积及不交和 | `of_perfect_classes_orthogonal_iff` 与 `of_perfect_classes_add_of_disjoint`。 |
| 非零原始幂等元 | `primitive_iff_unique_class`。原始性按原文定义为非零且不能写成两个非零正交幂等元的和。 |
| 可解情形恰有零、一 | `idempotent_iff_zero_or_one_of_solvable` 与 `burnside_zero_ne_one`。 |

必要性的有限下降在每一步取当前子群的阿贝尔化，再取极大真子群的原像。所得商为素数阶，且由引理 35.1 保持完美残余。最终项就是完美残余。每一步使用 Mathlib 的 $p$ 群固定点计数，定理 34.1 的整数标记像及引理 35.1 的等式直接接入。

[Lean 模块](BurnsideIdempotents.lean)在 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下通过隔离单目标严格编译。独立回放核对了 9 个类型样例、30 条新声明、8 条既有声明和 11 条 Mathlib 支撑声明，传递公理为 `propext`、`Classical.choice`、`Quot.sound`。模块可导入后，可用下列命令核对来源索引。

```sh
cd formalization
python3 verify_sources.py --index source-anchors/book-abstract-algebra/integral-burnside-idempotents-source-index.jsonl
```
