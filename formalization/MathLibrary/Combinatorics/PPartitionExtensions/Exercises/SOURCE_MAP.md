# 覆盖关系检查与下降集反演

本批复核练习 2.3 和 2.5 及两份配对题解。固定教材修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`。原样章快照未识别出原生 `h-*` 锚点，索引以固定修订、教材标识、原文行区间及两个 SHA-256 定位。[教材第 2 章](../../../../../books/enumerative-algebraic-combinatorics/02_p_partitions_of_small_posets.md) · [对应题解](../../../../../books/enumerative-algebraic-combinatorics/SOLUTIONS.md)

- 练习 2.3 第 127–131 行和题解第 142–154 行对应 `cover_conditions_iff_p_partition`。比较关系由有限区间内的覆盖链生成。沿链逐步接上局部弱不等式。若端点的标号下降，则或者前段端点的标号已下降，或者最后一对标号下降，两种情况都给出整段的严格批次不等式。
- 练习 2.5 第 143–151 行和题解第 172–180 行对应 `cut_coefficients_mobius_inversion`。`cutCoefficient` 从真实切点、端点正差和连续批次变量构造原文的单项式次数。`cut_block_boundaries` 验证内部累计指数恰给回切点，因此已核验的权重系数定理给出实际扩张计数。换序后，每张扩张的带符号贡献是未用切点的幂集交错和，只有下降集等于选定切点时贡献一。

在 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 中完成隔离严格编译。6 个 Lean 例证覆盖饱和链严格比较、块边界、固定扩张消去及单点偏序。独立枚举覆盖 24 个至多三元的偏序、4,198 个覆盖检查赋值和 469 个实际单项式系数与反演。来源重放检查 31 个声明，传递公理审计检查 67 个内核声明。[Lean 模块](CoversAndInversion.lean) · [来源索引](SOURCE_INDEX.jsonl) · [项目复核说明](../../../../README.md)
