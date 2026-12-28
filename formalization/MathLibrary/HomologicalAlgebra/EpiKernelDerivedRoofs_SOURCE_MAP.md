# The actual two-term kernel complex of an epi and derived roofs

- Exact source: [books/homological-algebra/09_homotopy_and_derived_categories.md:118–122](../../../books/homological-algebra/09_homotopy_and_derived_categories.md#L118-L122), SHA256 `62134ed0a0a5427c952080949015a325f8a9653e26389c636a05c10023134c22`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:257–261](../../../books/homological-algebra/SOLUTIONS.md#L257-L261), SHA256 `b10afe9a753927ad880df993f10c294975da5e085aa28df0da0263c7ea15e11c`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and Chapter 9 context 82–106 byte-identical in current source.
- Context SHA256: `b710f858c99a133c94a23548db3229c027ab351f41b88b6422f14cc47fa82889`.

## Mathematical scope

精确原题118–122、题解257–261和第九章相关上下文82–106在固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。在任意阿贝尔范畴中，q:B→C 为给定满态射，K 是 Mathlib 真实 HomologicalComplex.double (kernel.ι q)，negTerm/zeroTerm/outside 识别实际项仅 -1、0，differential 核证真正微分为核包含。aug 是到实际集中零次 C 的真实链映射，aug_zero/aug_neg 核证在零次是 q、负一次为零。row_shortExact 是真实核的泛性质得到的短正合列；mono_d/exactNeg 证明负一次真同调为零，exactOther 证明其余非零次正合。aug_quasiIso 在零次通过标准实际 shortComplex.quasiIso_iff_of_zeros 和与此真实短正合列的同构证明真正拟同构，其余次数用真实正合；H0/HOther 核证沿真正 homologyMap aug 将零次同调识别为 C，其他次数全零，且第一部分不假设投射。若仅额外假设 kernel q、B 均投射，kProjective 核验 K 有界上方且逐项投射并直接复用标准 KProjective 定理。augmentation_isIso 核证真实导出范畴中的增广同构，roof 是其逆后复合真链映射的 Q 像。homotopyDerivedEquiv 通过真实 K-projective Qh_map_bijective、真实 quotientCompQhIso 及增广同构，构造链同伦类到 C[0] 的任意实际目标复形的导出箭头的真正双射；homotopyDerivedEquiv_apply 核验该双射严格等于实际 roof，roof_surjective、roof_eq_iff_homotopy 核证所有真实导出态射都被覆盖，且两屋顶相等恰当真正链同伦存在。完整原题及配对题解，不重新实现已有一般 KProjective 或导出局部化理论，直接复用 Mathlib 而证明具体双复形与该真屋顶对应。

## Verification

All 26 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
