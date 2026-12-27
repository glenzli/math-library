# 循环差集的平移发展

本批对应《循环差集与对称区组设计》第1章，固定教材 Git 版本 `60824fdc9169614e9c27d38686b90b4f7387a47f`。第1章原文件的 SHA-256 为 `8f7a3ee46a990c014715bcdc4d0eb210134e52fb35d7a9d1fc3a85ac0681c615`。[教材来源](../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/01_cyclic_difference_sets_and_development.md)

[来源索引](SOURCE_INDEX.jsonl) 记录原文标题、行区间和两级 SHA-256。隔离教材的 Math Workspace 配置登记了 0 个 Lean 项目，原文含 0 个稳定 `h-*` 对象。正文用 Git 行区间定位，五道习题和对应题解保留原有 Markdown Book 标识。

| 原文对象 | Lean 对应 |
| --- | --- |
| 有序差计数、循环差集定义及式 (1.1) | `differenceCount` 筛选实际的有序对。`IsDifferenceSet` 指定基数与所有非零差的同一重数。`difference_count_eq_card_inter` 用第一分量和反映射证明交集计数。`difference_count_zero` 给出对角重数。 |
| 参数方程 (1.2) | `parameters` 按非零差把非对角有序对分纤维。点数为 `Fintype.card G`，计数和值域在自然数中。 |
| 简单对称设计 | `IsSimpleSymmetricDesign` 以 `Finset (Finset G)` 表示互异区组，区组总数等于点数。其余字段给出区组大小、异点对重数和 `2 ≤ k < Fintype.card G`。 |
| 由差集发展区组 | `development` 取 Mathlib 点态平移的像，`translate_injective` 排除重复平移。`development_is_symmetric_design` 给出设计、每点的度、异区组交数和点、区组的唯一平移。`vadd_mem_development` 证明区组族对平移封闭。 |

模块对一般有限加法交换群陈述。取 `G = ZMod v`，由 `ZMod.card` 得到原文的 `v`，而 `2 ≤ k < v` 蕴含模数非零。区组表达式 `s +ᵥ D` 采用 Mathlib 的左平移，交换律将其识别为原文的 `D+s`。定理中的两个正则性结论分别以 `∃!` 表示。点态作用的单位及合成沿用 Mathlib，计数证明沿用 `Finset.card_bij'`、`Finset.card_eq_sum_card_fiberwise`、`Finset.card_vadd_finset` 和 `Finset.card_image_of_injective` 的签名。原文的 `λ < k` 由参数方程直接比较两个自然数乘积。

本批登记的完整对象是上述定义、计数恒等式和正向发展定理。补集与重标记、逆向恢复、边界例和五道习题的模块化复核仍待登记。隔离循环群实例核对模 7 例的差集条件、七个区组、一对指定点的共现数及指定平移区组。

从 `formalization/` 用 Lean 4.29.1 严格检查 [Development.lean](Development.lean)。把私有 `.olean` 根放在 Lake 解析出的 `LEAN_PATH` 最前面后，可用 `python3 verify_sources.py --index MathLibrary/Combinatorics/DifferenceSets/SOURCE_INDEX.jsonl` 重放教材哈希、声明签名和逐声明公理。
