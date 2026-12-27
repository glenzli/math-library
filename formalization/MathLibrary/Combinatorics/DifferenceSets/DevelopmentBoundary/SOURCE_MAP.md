# 有序差表与发展区组的边界

本模块核对《循环差集与对称区组设计》第 1 章第 23、53 行。两个对象沿用原索引的定位和标识，保留修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 下的文件和行段 SHA-256。该教材快照没有 Math Workspace 原生对象锚点。 [教材原文](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/01_cyclic_difference_sets_and_development.md)

| 教材断言 | Lean 见证 |
| --- | --- |
| 例 1.1 的三个首项给出 $(6,4)$、$(1,5)$ 和 $(3,2)$ | `block7_ordered_difference_table` 过滤实际集合的笛卡积，列出全部不同元素的有序对及其差。三点区组和每个非零差一次的结论沿用 `block7`、`block7_difference_set`。 |
| 空集与全集的平移恒定 | Mathlib 的 `Finset.vadd_finset_empty`、`Finset.vadd_finset_univ` 给出各平移的等式。`empty_development`、`full_development` 在实际发展区组族中分别得到唯一的空区组和满区组。 |
| 单点集的平移互异，且得到全部单点集 | `singleton_shifts_injective` 用平移消去律，`singleton_development_mem_iff` 用 $b-a$ 把 $\{a\}$ 平移到 $\{b\}$。 |
| 模六的 $\{0,2,4\}$ 有非零周期 $2$，差次数不均 | `even6_nonzero_period` 核对实际平移。`even6_difference_count` 对六个剩余类计算实际有序差次数，偶数类为三，奇数类为零。 |

均匀非零差与 $\lambda<k$ 排除非零周期的结论沿用 `translate_injective`。 [发展区组](../Development.lean) · [原三点差集](../WorkedExamples/Cyclic.lean)
