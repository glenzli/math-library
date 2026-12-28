# Actual three-term integer chain: multiplication by six and reduction modulo three

- Exact source: [books/homological-algebra/02_chain_complexes_and_chain_homotopy.md:125–129](../../../books/homological-algebra/02_chain_complexes_and_chain_homotopy.md#L125-L129), SHA256 `d24f24ce006e3f0578ad2c17e1fac04739fb5fb701c10bba9cd9d169dc153a56`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:43–53](../../../books/homological-algebra/SOLUTIONS.md#L43-L53), SHA256 `d7c01240bbf0b04624613a1b4f860f69ba74ab6bc033c0772fa9a95b5fecc748`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and relevant 5–24 and 26–32 byte-identical in current source.
- Context SHA256: homology definitions `bcb7fe79bf1b016dd62a77ba64dd99d7886f75d72bf2fd2bbbe784db7a568362`, integer two-term complexes `6d81c76d8e3fead20a1409490c530450c3dd3ba7c2a39d465ea3491fb3f2941e`.
- Existing dependency at fixed Git HEAD: `formalization/MathLibrary/HomologicalAlgebra/IntegerResolutions.lean`, SHA256 `5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898`.

## Mathematical scope

精确原题125–129、题解43–53及定义和循环整数复形上下文5–24、26–32在固定HEAD、独立数学审核R01树29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6及当前工作树逐字一致。复用已在固定HEAD发布、模块字节一致的 IntegerResolutions（SHA256 5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898）之实际整数循环列乘法和约化箭头及短正合性。真正 ChainComplex.of 以 Z、Z、Z/3 在次数2、1、0为项，实际相邻微分分别乘6和模3约化；differential_square 从整数相乘可除3证明真实微分平方为零，chain_d21/10核验两个实际微分，degree≥3确为零对象。cycleCoordinate 以真实循环核泛性质与模3整数短正合列首箭头的核泛性质构造链的 cycles 1 到整数的实际同构，cycleCoordinate_comm/inverse 严格给出包含即乘3，完全确认循环正是3Z。boundaryCoordinate 将实际从次数2到循环的边界坐标读成乘2，亦即在原整数项为6Z。由真实 cycleQuotientRow 与短正合整数模2列的同构，证明 quotient 正合且满；H1 用真实链 homologyIsCokernel 与该余核泛性质得到真实同调 H₁≅Z/2，而非仅比对基数。H1_coordinate 与 representative_actual、H1_representative 验证同构是明确代表 [3t]→[t]_2。H0_zero 用模3满射及端点零项得正合，H2_zero 用乘6单射得正合，H_other_zero 逐次核验所有非1次的实际同调对象均为零。仅计该完整配对练习，不重复旧模2正合反例或一般短正合分裂定理、不计上下文其他定理。

## Verification

All 32 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
