# The actual cone of integer multiplication six and its long exact sequence

- Exact source: [books/homological-algebra/03_shifts_mapping_cones_and_long_exact_sequences.md:129–133](../../../books/homological-algebra/03_shifts_mapping_cones_and_long_exact_sequences.md#L129-L133), SHA256 `84cf0e1f930dfbffd5b736b793af5a368418d3408b0bbf602e53523f848a9e31`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:91–95](../../../books/homological-algebra/SOLUTIONS.md#L91-L95), SHA256 `2c3132380e66f310174bec1e053de0621f30788bf1a05aa8f393274acc001687`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and Chapter 3 context 5–30 and 105–125 byte-identical in current source.
- Context SHA256: definition `3c9a70ea68dc8fa22ed70c03ca950424c7dc63c89cf52de9dd36f04dc8e96394`, LES `f048eccadd71a15b618d7a8f68f5071518eb66ed3ca89b746cc609e21b2a968f`.

## Mathematical scope

精确原题129–133、题解91–95和定义/命题3.3上下文5–30与105–125在固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。S 是真实集中零次整数模，f 是单项复形函子作用在真实乘6映射（six_apply 明确逐元素核证乘6），fZero 核验其在零次对自然坐标是乘6。cone 就是 Mathlib 的 CochainComplex.mappingCone f，coneOne/Zero 通过实际双积的零分量识别两项是整数模，coneOutside 证明其他项全零。differential 通过真锥微分和单项复形零微分识别实际非零微分为乘6。T 是真实锥三角由 DerivedCategory.Q 映入实际标准导出范畴、T_distinguished 由标准库核证；firstH0_map 通过同调与导出同调函子的自然比较和单项复形同调自然同构证明真实长正合列 H0 的第一箭头是乘6；sideH1Zero/sideH2Zero 核证其余次数左右项全零。firstH0_mono 证明此真箭头单；connectingNegZero 用真实长正合列的 mono_iff 对应真实连接映射为零；thirdHOtherZero 用真实 LES 的 exact₃ 和两端零或连接映射零得全部非零次数真同调为零。thirdMapH0_epi 用 LES epi_iff 与 H1(S)=0 得真正第二箭头满；row_shortExact 来自真正 exact₂，结合上述单及满。thirdH0 取实际余核与真实乘六、模六约化的整数短正合列的余核同构，得到 ZMod6，coneH0/coneHOtherZero 沿真实 homologyFunctorFactors 比较传回原锥。完整原题及配对题解；未声称重新证明一般长正合列。已发布依赖 HEAD/live SHA256一致：{'FlatModules': 'a837af486c9ac5dfe572754df61c5762ae30d77b76b7017d1774933bf52d9e0b', 'IntegerResolutions': '5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898'}。

## Verification

All 36 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
