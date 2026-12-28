# PID 基本块的真实同伦类与幽灵映射复合例（练习35.2）

来源：《同调代数》第35章 [练习35.2](../../../books/homological-algebra/35_pid_homotopy_mapping_blocks_and_square_zero_ghosts.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，72–76行，`ch35-ex02`，区间 SHA256 `03e0b7d1156a39aeb764932209ac096b1128065f33db8e11b000f144e36a12bf`，整章 SHA256 `72f5083cb4e5b4020b59797edb8122741a7738744fa37c1318dbb9af0a4231e0`。

配对 [练习35.2 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十五章)，同固定修订，1251–1255行，`ch35-ex02-answer`，区间 SHA256 `954bab6e523a45f5c2ee74618d5bab2dc43154ef71419cca9bd5276d1e593f0d`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。两个唯一 ID 块固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）、当前工作树相应块逐字一致，不修改教材。第35.4题答案固定 HEAD 与严格审校版本不同，按指示已无改动释放原拟处理工作，此处不触及该范围。

[Lean 源码](PIDGhostCompositionExamples.lean) · [局部来源索引](PIDGhostCompositionExamples_SOURCE_INDEX.jsonl)

## 真实复形和链映射

- `intMul` 及实值/乘法/加法/标量相容证明使用真实整数自由模线性映射；`intMap_eval`、`intMap_eq` 核证实际每个秩一自由模同态由单位像唯一决定。
- `P0`、`P1`、`P2`、`F1` 是真实 Mathlib ChainComplex（非只定义映射的坐标代数），各次对象与微分明确，`sq0/sq1/sq2/sqf` 核证真实链条件，`P0_d/P1_d/P2_d/F1_d` 读出实际微分。P0/P1/P2 下层次数分别0/1/2、上层次数加一，微分真实乘 a，F1 仅自由单项次数1。
- `sameMap` 的真实链映射条件为 $bv=au$，对具体 f:P₀(6)→P₀(3) 下层1、上层2 严格验证。 `ghost` 是实际 P₀(a)→F₁ 上层系数 r 的唯一重叠分量；具体 g:P₀(3)→F₁ 系数1。`gf` 直接证明实际链复合 f≫g=ghost 6 2，不将同伦类运算作为假设。
- `adjacent01`、`adjacent12` 是实际两个相邻次数块的唯一重叠分量链映射；`adjFirst`、`adjSecond` 取参数和系数 (2,2,1)。`adjacent_composite_zero` 逐次证明实际链复合为零，而非事后同伦等于零。

## 真同伦类与完全群/模坐标

- `ghostHomotopy`、`adjacent01Homotopy`、`adjacent12Homotopy` 分别构造真实 Mathlib Homotopy，逐次核验实际同伦恒等式，完成可除系数给出零同伦的充分性；`ghost_homotopic_zero_iff`、`adjacent01_homotopic_zero_iff`、`adjacent12_homotopic_zero_iff` 从实际 Homotopy.comm 方程在唯一重叠位置的单位值推出零同伦时 $a\mid r$，从而精确双向判据，不是仅有必要条件。后一两者证明共同模数为 a 的相邻块。
- `ghost_all_maps`、`adjacent01_all_maps`、`adjacent12_all_maps` 证明实际任意链映射都由那个重叠整数系数给出；相应 Linear 构造验证实际系数加法/标量线性。 `Q` 是真正 Mathlib HomotopyCategory quotient，三个 ClassMap 经其实际线性映射获得。三个 Class_ker、Class_surj 确定真实 HomotopyCategory Hom 模的整数线性参数化全部满射，核正是实际整数主理想 (a)。
- `residueIso`、`residueIso_cast` 复用标准整数商到 ZMod 的环等价和真实线性核商同构；`ghostIso`、`adjacent01Iso`、`adjacent12Iso` 因此是从 ZMod a 到实际 HomotopyCategory Hom 的真正整数线性等价，并逐个整数代表对应实际链映射类。具体 `gf_class` 真实类等于 2 mod6 且 `gf_class_nonzero` 核证非零；`g_class/g_class_nonzero` 核证 g 为 1 mod3 非零；`ordinary_ghost_class_composite_nonzero` 核证在真正同伦范畴的实际复合仍非零。`adjacent_first_class/second_class` 真实对应 1 mod2，`adjacent_first_class_nonzero/second_class_nonzero` 均非零，是实际 ZMod2 生成元；`adjacent_classes_composite_zero` 在真实同伦范畴的后果也为零。

## 实际同调作用

- `p0_upper_homology_zero`、`p1_upper_homology_zero` 用实际 cycles inclusion/ homologyπ、非零整数乘法核为零及真正范畴 HomologyMap，证明上层支撑的映射在所有真实同调次数均为零。应用到 g、gf 及两条邻次映射，`g_homology_zero/gf_homology_zero/adjacent_first_homology_zero/adjacent_second_homology_zero` 均为真实同调映射等于零，而各关键同伦类实际非零。
- `p0OpcyclesIso` 复用已经验证的 IntegerResolutions 中真实整数循环短正合序列，通过真实余核泛性质构造零度 opcycles 到 ZMod 的等价，`p0OpcyclesIso_comm` 核验降商兼容；`f_homology_nonzero` 从实际同调与 opcycles 的自然性、真实单位余类 1 mod3 非零，证明原始同次 f 在零度真实同调上可见。因此例子确实是一条普通（可见）映射与一条同调零映射复合不必为零，而两条所示真幽灵映射复合在链级已零。

完整核证练习及配对答案的各项数学结论，不将本题例子的验证冒认为已证明正文任意有限自由 PID 复形的一般平方零定理35.2或全映射表35.1。06:00后仅本地保留验证，不提交推送。
