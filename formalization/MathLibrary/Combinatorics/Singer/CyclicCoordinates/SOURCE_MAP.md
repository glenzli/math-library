# Singer 单位商群的循环坐标

本条覆盖教材第 2 章第 15–19 行，固定源修订为 `60824fdc9169614e9c27d38686b90b4f7387a47f`。索引沿用原条目标识 `cyclic-projective-quotient` 与相同的字节区间和双哈希。汇总时以本条完整证据取代原来的 `pending` 记录。定理 2.3 的整条记录仍为 `partial`。[教材第二章](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/02_singer_difference_sets_from_trace.md)

| 原文对象 | Lean 对应 |
| --- | --- |
| 一维子空间与整个 `Lˣ/Kˣ` | `unit_quotient_eq_iff_smul` 给出同类恰等价于相差基域单位倍数的准则。`one_dimensional_subspaces_equiv_unit_quotient` 结合 Mathlib 的射影化与一维子空间等价得到所需双射。 |
| 商群阶 `(q³−1)/(q−1)=q²+q+1` | `base_scalar_units_card` 用 `Units.map_injective` 计单位像。`unit_quotient_card` 使用商群 Lagrange 公式、三维空间基数和有限几何和公式。基域是有限域，故 `q−1` 为正，可在基数等式中除去。 |
| 选定生成元的幂标号 | `unit_quotient_generated` 用商映射的满射性与保持整数幂证明所选生成元的像仍生成商群。`unit_quotient_coordinates` 复用 `zmodMulEquivOfGenerator`，并在 `unit_quotient_coordinates_intCast` 给出任意整数幂的映射等式。`unit_quotient_coordinates_add_one` 给出乘生成元像与编号加一的对应。 |

`Multiplicative (ZMod v)` 将 `ZMod v` 的加法写成群乘法，域上的生成元仍是定理传入的原单位生成元。三次扩张的阶假设是 `Module.finrank K L = 3`，其中 `q = Nat.card K`。

单位子群复用 [射影计数模块](../ProjectiveCount/KernelDirections.lean) 的 `base_scalar_units`，从结果树 `5deb451db3219f107b8b0e5cd3d79190e300619b` 原字节重编。[迹核模块](../TraceKernel.lean) 的依赖字节来自结果树 `aa535685e6ede8a87ac81077823be6c47fc394ec`。隔离教材快照含零个原生 `h-*` 锚点，按 Git 版本、原文区间双哈希和声明签名复核。工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。[复核流程](../../../../README.md)
