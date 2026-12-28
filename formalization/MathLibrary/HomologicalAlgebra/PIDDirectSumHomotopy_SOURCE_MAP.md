# PID 不同模数直和基本块的真正同伦 Hom 分类（练习35.3）

来源：《同调代数》第35章 [练习35.3](../../../books/homological-algebra/35_pid_homotopy_mapping_blocks_and_square_zero_ghosts.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，78–82行，`ch35-ex03`，区间 SHA256 `35ccd9b220edf214d0b8941d1b0099db998b47f469a1659d88ee0cde81d006cc`，整章 SHA256 `72f5083cb4e5b4020b59797edb8122741a7738744fa37c1318dbb9af0a4231e0`。

配对 [练习35.3 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十五章)，同固定修订，1257–1261行，`ch35-ex03-answer`，区间 SHA256 `f848faf0896f30a48a9b1193a0cebc4d3c6e20f1d8537cf8d9b8af565fb77d07`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。两个唯一 ID 块在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）与当前工作树逐字一致。未触及第35.4题及其不一致答案。

[Lean 源码](PIDDirectSumHomotopy.lean) · [局部来源索引](PIDDirectSumHomotopy_SOURCE_INDEX.jsonl)

## 真正链复形及同伦分类

- `C a` 是实际 Mathlib ChainComplex，次数一为 ℤ、次数二为 ℤ×ℤ，真实微分为 (x,y)↦ax。`iP/pP/iF/pF` 是 P1(a) 和 F2 的四条实际链映射；`iP_pP/iF_pF` 核证各自复合恒等，`iP_pF/iF_pP` 核证交叉复合为零，`directSum_total` 证明两投影后包含之和为恒等。由 `actualBicone` 及 `actualBiconeBilimit` 得到真正的二元双积，`actualDirectSumIso` 给出 F2⊞P1(a)≅C(a)，并非只计算抽象矩阵空间。
- `pairMap_eval/pairMap_eq` 证明任意整数二元自由模同态由两个基向量的像唯一决定。真实链映射 `f46 t r s` 的低层系数3r、高层矩阵 ((2r,0),(s,t))，`f46_all_maps` 用真实交换微分方程证明每一条实际链映射都由这三个参数给出。参数分别对应自由、挠同次、相邻幽灵。`F2_to_P1_zero` 更独立核证第四块真的为零链映射，原因是目标顶部微分乘6的核为零。
- `f46Homotopy` 在唯一有效同伦次数构造 ℤ→ℤ² 的真实线性同态，逐次验证 Homotopy 恒等式；`f46_homotopic_zero_iff` 从真实同伦方程反推必要性并构造充分性，得到 **零同伦 iff t=0、2|r、4|s**。`classMap` 通过真正的线性同伦范畴商函子，`classMap_surj` 证明满射；`classMap_ker` 与整数到 ℤ×ZMod2×ZMod4 的归约映射具有同一个实际线性核；`actualIso` 利用两核商同构给出真正整数线性等价，`actualIso_coordinates` 精确每个代表；`actualBiprodHomIso` 将该等价传输至原题逐字的真实双积对象的同伦范畴 Hom。因此所求正是 ℤ⊕ℤ/2⊕ℤ/4。

## 真正同调检测与各块的数学含义

- `p1OpcyclesIso/p1OpcyclesIso_comm` 由实际循环整数短正合序列的余核泛性质取得低层 opcycles≅ZMod a，`p1HIso/p1Rep` 用实际零出微分的同调同构，`p1Rep_natural` 核证真实同调在链映射上的自然性。`torsionBlock_H1` 由真同调映射，将 1 mod4 送至 3r mod6。
- `KilledFour` 是 ZMod6 上乘4的实际线性核；`killedFourIso`、`killedFourIso_cast` 复用已证明的 gcd 同构，`killedFour_values` 核证恰好0和3。`torsionBlock_detected` 精确核证该挠坐标即真实次数一同调的作用在生成元上的值，从而不是只验证群的大小。
- `F2HIso` 由真实同调和 opcycles 的同构给出 F2 的次数二同调是 ℤ；`F2Rep_natural` 核证真实同调自然性；`freeBlock_H2` 证明自由对角系数 t 就是实际次数二同调映射在生成元上的值。
- `ghostBlock_homology_zero` 复用真实 P1 上层映射的同调消失，`ghostBlock_factor` 核证相邻纯幽灵链映射的实际分解，`ghost_homology_zero` 核证其所有实际同调映射均零；`ghost_generator_nonzero` 证明该分量的生成元在真实同伦范畴非零。`f46_homology_zero_iff` 最后给出全参数的严格双向结论：全部实际同调映射为零恰当且仅当 t=0、2|r，故同调检测恰只能漏掉 ℤ/4 的第三项。没有把“某个元素不可见”冒认为整个核的结构。

## 依赖与验证边界

`PIDGhostCompositionExamples` 是上一具体例题35.2的真实复形、整数秩一线性映射、循环余核和上层同调消失的本地冻结前置模块，WorkResult tree `356782875f8381283b943487e4c580169efbd3ee`，前置 Lean SHA256 `3a225847b825cd86cde20a9878061abe59006ea6bd5852f5f7a02081ec241841`。`CyclicModules` 为已在固定 HEAD 的模块，Lean SHA256 `d34baf1711deb5471c56b60011672febd11339b9549bfbafc68fd30f69f2ad6a`，复用其已证明的乘法核 gcd 同构；不重新发明 Mathlib 内核结论。完整核证具体练习和配对答案，不冒认正文35.1的任意 PID 全块表或35.2的一般平方零定理。06:00 后仅本地验证和冻结，不提交推送；未修改旧模块、教材、共享入口。
