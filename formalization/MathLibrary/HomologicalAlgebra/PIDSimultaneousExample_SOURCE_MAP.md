# 整数三项复形的真实同步分块与同调（练习34.1）

来源：《同调代数》第34章 [练习34.1](../../../books/homological-algebra/34_pid_chain_smith_blocks_and_homotopy_classification.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，56–60行，`ch34-ex01`，区间 SHA256 `cb6c8968e219188b0632b87642d26055a8600526cfe4f18fbd019689f367eaea`，整章 SHA256 `235bed8d65ba94fdb7006366b7b033a23c1c83470b6e2bffe20636bbc5f7e668`。

配对 [练习34.1 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十四章)，同修订1213–1217行，`ch34-ex01-answer`，区间 SHA256 `5fe1b77c9f03cb497356c02e7eb452246fce7f60201b1df7c0cf25028783e698`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。引用二项块定义及其同调的17–22行区间 SHA256 `4f35d3c82b1a3ec7ac1715c95223b0ff50c6dc263b768620864646ce5e9489ae`。题、答、该定义三个精确块均与固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）和当前逐字一致。

[Lean 源码](PIDSimultaneousExample.lean) · [局部来源索引](PIDSimultaneousExample_SOURCE_INDEX.jsonl)

- `row` 和 `col` 是真实 Mathlib 整数线性映射，矩阵分别 (3,6) 与 (−10,5) 的列；`col_row_zero` 核证真实复合为零，`C` 是真正 ChainComplex，次数0、1、2分别为ℤ、ℤ²、ℤ，其余自然数次数零。它代表原题给定非负支撑复形（负次数按零延拓）。
- `middleV/middleU` 精确为 v=(−2,1)、u=(1,0)；`middleBasisEquiv` 以 (r,s)↦(−2r+s,r) 与 (x,y)↦(y,x+2y) 真实整线性互逆，证明二向量确为整数基；`middleBasis_det` 核证行列式−1。`row_kernel` 与 `row_image` 精确证明实际核由v生成、实际像为3ℤ；`row_v/row_u/col_one` 验证 d₁v=0、d₁u=3、d₂1=5v。没有把同时可对角化当作已知。
- `i0/p0` 是 P₀(3) 与 C 之间真实链映射，分别经 u 的包含与 u 坐标 x+2y 投影；`i1/p1` 是 P₁(5) 与 C 之间真实链映射，分别经 v 的包含和 v 坐标 y 投影。各真微分交换、同块复合恒等、交叉复合零逐次核证；`total` 证明两个实际投影后包含之和为恒等。`bicone/bilimit` 由实际四条链映射构造 Mathlib 二元双积极限兼余极限，`simultaneousIso` 因而给出真正的链复形同构 C≅P₁(5)⊞P₀(3)，不是仅有同调同构。
- `homology_zero_of_iCycles_zero`/`homology_zero_of_Xzero` 用实际 cycles 单射和 homologyπ 满射证明零同调；`P0_upper_zero/P1_upper_zero` 由真正非零整数乘法核为零核证各上层同调零，其他非支撑次数零亦严谨证明。`total_homology` 将实际链复合和加和经真正同调函子转移；`H0_block_iso/H1_block_iso` 由两个实际块的包含投影诱导真实同调同构。`H0_iso/H1_iso` 接实体循环余核同构，得到 C 的真实 H₀≅ZMod3 与 H₁≅ZMod5；`homology_others_zero` 对所有其他自然数次数核证实际同调对象为零。

完整证明本具体练习与配答，不宣称新完成任意有界有限自由 PID 复形的一般 Smith 分块定理。本模块复用精确冻结本地前置：
- `PIDGhostCompositionExamples.lean`，tree `356782875f8381283b943487e4c580169efbd3ee`，SHA `3a225847b825cd86cde20a9878061abe59006ea6bd5852f5f7a02081ec241841`（真实 P0/P1、整数线性坐标）。
- `PIDMixedModuliHomotopy.lean`，tree `76d5e23e3f388ced7b0b15cb752a326769ef1a7a`，SHA `4fcd1fd1fd142e4c21fd9738523b41e49cc034b760e3216ecc76e862efe0d4f2`（H0Iso）。
- `PIDDirectSumHomotopy.lean`，tree `c0191f530dba0a5bf6af194936d319ef8eec0c3c`，SHA `645971f74a8f38e07cfcb496cd28e1640ce4bf10510c59bede73bbc48e25c8bb`（p1HIso 及真实坐标线性映射）。

后续独立验收须先核对上述冻结前置并按依赖顺序编译。只本地验证冻结，06:00后不提交推送；未改旧模块、教材、共享入口或受限范围。
