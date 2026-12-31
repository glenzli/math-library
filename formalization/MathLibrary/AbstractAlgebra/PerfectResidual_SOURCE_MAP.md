# 《抽象代数》第 35 章完美残余

| 原书对象 | 状态 | Lean 对应 |
| --- | --- | --- |
| 引理 35.1，正文第 11–13 行 | `proved` | `ambient_residual_eq_of_solvable_quotient` 证明任意有限群内，正规包含且商可解时两个完美残余相等。 |
| 练习 35.2，正文第 74–78 行，配答第 1129–1133 行 | `proved` | `residual_characteristic`、`map_residual_aut` 证明自同构不变性。`ambient_residual_mono` 不要求正规性。`ambient_residual_le_of_solvable_quotient` 给出反向包含用到商可解的步骤，`alternating_five_residual_counterexample` 在实际的 $A_5$ 上证明该步骤可失败。 |

[Lean 模块](PerfectResidual.lean)将第 9 行定义的 $P(H)$ 表示为派生子群的交。派生子群阶数取得最小值后，包含与等阶给出稳定性。稳定项完美且特征，其商可解。任意使商可解的正规子群都包含该项。不同 $H$ 的残余经子群包含映射在同一有限群内比较。

[来源索引](../../source-anchors/book-abstract-algebra/perfect-residual-source-index.jsonl)记录原文、配答与[稳定锚点](../../source-anchors/book-abstract-algebra/35-perfect-residual.md)的哈希。原书固定于 `6f4b415d6c45dd7d20e41ce8e4eee7ab393280f4`，选定片段与验收时工作区字节一致。

Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，单模块隔离严格编译与独立类型回放通过。派生列及其同态性质、完美群接口、交错群的单性与平凡中心来自 Mathlib。已回放本模块 20 条公开声明和 13 条 Mathlib 支撑声明，仅检出 `propext`、`Classical.choice`、`Quot.sound`。整幂等元分类定理 35.2 仍待独立验收。

模块在固定工具链下可导入后，可用以下命令核对来源索引及其声明。

```sh
cd formalization
python3 verify_sources.py --index source-anchors/book-abstract-algebra/perfect-residual-source-index.jsonl
```
