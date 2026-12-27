# Singer 差集中的迹核

本批对应《循环差集与对称区组设计》第2章，固定教材 Git 版本 `60824fdc9169614e9c27d38686b90b4f7387a47f`。第2章原文件的 SHA-256 为 `86293de15b4d8a11f5578f8ad3108e023eb787db100317acc0377dd4155a032f`。[教材来源](../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/02_singer_difference_sets_from_trace.md)

[来源索引](SOURCE_INDEX.jsonl) 记录原文标识、行区间和两级 SHA-256。隔离准备时，教材原文有 0 个稳定 `h-*` 对象，配置有 0 个 Lean 项目。正文按固定 Git 行区间定位，习题和题解保留原有 Markdown Book 标识。

| 原文对象 | 对应与范围 |
| --- | --- |
| 引理 2.1 的乘法群循环性 | 由 Mathlib 的 `isCyclic_of_injective_ringHom` 应用于有限域单位群的嵌入。 |
| 三次扩张的迹公式 | `FiniteField.algebraMap_trace_eq_sum_pow` 对一般有限扩张成立。隔离 Lean 检查把求和长度化为 3，得到嵌入 `L` 后的 `x + x ^ q + x ^ (q ^ 2)`，其中 `q = Nat.card K`。 |
| 迹零子空间 | `trace_kernel_finrank` 用 Mathlib 的迹满射性与秩零度公式给出二维核。 |
| 引理 2.2 的非退化配对与泛函线性无关 | 直接使用 `Algebra.traceForm` 和 `traceForm_nondegenerate`。在非退化配对给出的单射下，`trace_inverse_covectors_independent` 将两泛函识别为 `1` 与 `a⁻¹` 的像。若某个底域标量把后者送到前者，乘回 `a` 得到 `a` 属于底域，和假设矛盾。 |
| 定理 2.3 的维数步骤 | `common_trace_kernel_finrank` 证明两泛函的积映射满射到 `K × K`，并用秩零度公式得公共核维数为 1。定理 2.3 整体登记为部分完成。 |

新声明适用于有限维可分域扩张。`a ∉ Set.range (algebraMap K L)` 蕴含 `a ≠ 0`，对应原文的 `a∈Lˣ∖Kˣ`。第二泛函的取值通过 `Algebra.traceForm_apply` 展开为 `Algebra.trace K L (a⁻¹ * x)`。两核相交的成员条件在隔离 Lean 检查中展开为原文的两个迹方程。有限域特化中，可分性由标准实例提供。

Singer 差集的陪集构造、代表元独立性、区组的点数及差集交数、射影平面识别和习题证明仍待后续形式化。独立的有限枚举核对了模 2 和模 3 两个三次扩张中所有非底域乘子所给的公共核大小。

从 `formalization/` 用 Lean 4.29.1 严格检查 [TraceKernel.lean](TraceKernel.lean)。把私有 `.olean` 根置于 Lake 解析后的 `LEAN_PATH` 首位，再用 `python3 verify_sources.py --index MathLibrary/Combinatorics/Singer/SOURCE_INDEX.jsonl` 重放来源哈希与声明。
