# 相交族的边界例与非平凡例

索引对应《相交族与位移法》第二章习题 2.4、2.5 及配对解答，固定原文修订为 `60824fdc9169614e9c27d38686b90b4f7387a47f`。教材标号 $a$ 对应 `Fin n` 中值为 $a-1$ 的元素。该快照的原生 Math Workspace 锚点数为零，索引使用教材原有的题目、题解标识与 Git 双哈希。[习题第 76–86 行](../../../../../books/msc-05-intersecting-families-and-shifting/02_star_uniqueness_and_reverse_shifting.md) · [解答第 65–77 行](../../../../../books/msc-05-intersecting-families-and-shifting/SOLUTIONS.md)

| 原文分项 | Lean 对应 |
| --- | --- |
| 习题 2.4 的十个三元集组成相交族 | `boundary_family` 实现两类三元集。`boundary_intersecting` 验证同时含 $1,2$ 的成员与所有成员相交。两个二元余集若不交，就互为补集并获得相同的标号。 |
| 原族无公共点，施行位移后成为中心 $1$ 的单星 | `boundary_double_label_intersection` 核对四个同时含 $1,2$ 的成员的公共部分。`boundary_no_common_label`、`boundary_not_star` 排除原族的中心。`boundary_shift_moves` 核对 $\{2,3,4\}$ 和 $\{2,5,6\}$ 是仅有的位移来源、各自的目标在原族中缺席。`boundary_shifts_to_star` 验证实际单点 UV 压缩的整个输出。 |
| 习题 2.5 的族相交且无公共点 | `nontrivial_family` 将 $B=\{2,3,4\}$ 加入所有含 $1$ 且与 $B$ 相交的三元集。`nontrivial_intersecting` 验证所有成员相交。`nontrivial_no_common_label` 对每个候选 $b\in B$ 从 $B\setminus\{b\}$ 取另一点，与 $1,5$ 一同构造反例。 |
| 基数 $1+\binom72-\binom42=16$，严格小于 EKR 上界 $21$ | `disjoint_star_count` 删去中心，把与 $B$ 不交的星中三元集双射到四元余集的二元子集。`nontrivial_card` 与 `nontrivial_strict_ekr` 分别核算基数及严格比较。`Finset.erdos_ko_rado` 对应原书的通用上界。 [定理 1.3](../../../../../books/msc-05-intersecting-families-and-shifting/01_shifting_and_ekr_bound.md) |

单星使用 [逆位移模块的定义](../ReverseShifting/Star.lean)。基数计算使用 [单星计数定理](../EKREquality/Classification.lean)。位移使用 Mathlib 的单点 UV 压缩。
