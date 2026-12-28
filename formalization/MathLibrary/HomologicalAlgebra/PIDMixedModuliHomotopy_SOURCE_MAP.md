# PID 不同模数基本块的真实同伦映射分类（练习35.1）

来源：《同调代数》第35章 [练习35.1](../../../books/homological-algebra/35_pid_homotopy_mapping_blocks_and_square_zero_ghosts.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，66–70行，`ch35-ex01`，区间 SHA256 `7ed86b952488e9af30bee7e5d1db5532551c4cf51908e2ce84c7ad8e53c3c534`，整章 SHA256 `72f5083cb4e5b4020b59797edb8122741a7738744fa37c1318dbb9af0a4231e0`。

配对 [练习35.1 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十五章)，同固定修订，1245–1249行，`ch35-ex01-answer`，区间 SHA256 `6545345173f6fc003fbe13d35bb7ded1419167e5cba6567524f6ef4d967a251e`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。两个唯一 ID 块在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）与当前工作树逐字一致；未处理35.4的不同版本答案。

[Lean 源码](PIDMixedModuliHomotopy.lean) · [局部来源索引](PIDMixedModuliHomotopy_SOURCE_INDEX.jsonl)

## 真实复形、任意链映射与零同伦

- 复用 `PIDGhostCompositionExamples` 中由整数乘法构成的真实 Mathlib ChainComplex P0、P1 及链映射；此本地前置 WorkResult 的冻结树为 `356782875f8381283b943487e4c580169efbd3ee`，Lean 源 SHA256 `3a225847b825cd86cde20a9878061abe59006ea6bd5852f5f7a02081ec241841`。
- `same69` 的下、上层系数为 3r、2r，真实可交换微分方程为 9·2r=6·3r；`same69_all_maps` 从任意真实链映射的交换微分方程推出这一形式。`same69Homotopy` 构造参数3c的真实同伦，`same69_homotopic_zero_iff` 从实际同伦方程反推 3 整除参数，得到充要条件。
- 相邻 P0(6)→P1(9) 由实际唯一重叠整数系数 r 表示（复用 `adjacent01_all_maps`）。`adjacent69Homotopy` 在两处实际同伦分量取 -c、c，使 6(-c)+9c=3c；`adjacent69_homotopic_zero_iff` 从真实同伦方程推出3整除系数。两个分类不是把同伦类等价关系定义为模3，而是从实际 Mathlib Homotopy 推导得到。

## 两个真实同伦范畴 Hom 群与题解的指定代表

- `same69Linear`、`adjacent69Linear` 核验真实链映射参数化线性；`Q` 为实际 Mathlib HomotopyCategory quotient，`same69ClassMap`、`adjacent69ClassMap` 是经过真实线性函子的参数化。`*_Class_ker`（源码 `same69Class_ker`、`adjacent69Class_ker`）和相应 `*_surj` 证明核正为整数主理想 (3)，像为整个真实同伦范畴 Hom 模。`same69Iso`、`adjacent69Iso` 因而均是真实 Hom 模与 ZMod3 的整数线性等价；`*_Iso_cast` 逐个整数代表核验映射类。两项参数1均为真非零生成元。
- `KilledSix` 是 ZMod9 中乘6的实际线性核。`torsionCoordinate` 复用已证明的 ZMod 乘法核 gcd 同构，`killedSix_values` 真核证恰为 0、3、6；`same69TorsionIso` 给出同次映射 Hom 与该实际子模的线性等价，参数 r 的值即 3r 模9，生成元 r=1 的上下层实际为 (3,2)。
- `mixedIdeal` 证明整数理想 (6,9)=(3)；`adjacentIdealIso` 为实际商模 Z/(6,9) 与相邻映射 Hom 的线性等价，`adjacentIdealIso_mk` 对每个整数的实际商类核验对应链映射类，尤其 r=1 对应题解生成元。`adjacent69_homology_zero` 是在全部自然数次数的实际同调映射为零。

## 实际同调与可见性

- `H0Iso` 由真实零度同调同构 opcycles 和实际整数循环余核构造；`H0Representative_comm`、`H0Representative_coordinate` 证明实际链元素到真实同调余类的坐标；`H0Representative_natural` 用真实 Mathlib homologyι 自然性验证链映射的作用。
- `same69_H0_on_one` 证明真实零次同调映射将 1 模6 送到 3r 模9，`same_generator_H0` 和 `same_generator_homology_nonzero` 证明指定生成元可见；`same69_class_detected` 更核证同伦类到乘6零子模的坐标正是该真实同调映射在1上的值。未以抽象群基数替代真正同调作用。

完整核证练习35.1及配对解答的具体两块映射群、同余代表及同调作用，不冒认正文任意 PID 基本块的全映射表（命题35.1）已经证明。依赖上述未提交的本地35.2前置模块；所有成果06:00后仅保留本地，不提交推送，不改教材及共享入口。
