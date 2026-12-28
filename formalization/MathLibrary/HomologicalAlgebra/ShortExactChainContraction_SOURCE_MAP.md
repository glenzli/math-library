# Contraction of an actual short exact chain and projectivity boundary

- Exact source: [books/homological-algebra/09_homotopy_and_derived_categories.md:124–128](../../../books/homological-algebra/09_homotopy_and_derived_categories.md#L124-L128), SHA256 `504cbbca7ef5b291622acba51f295b3c1e50fe7f208e52c1863d43e54eab11f1`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:263–267](../../../books/homological-algebra/SOLUTIONS.md#L263-L267), SHA256 `401c01a6e94bb72b4d884619e6be08cf59291a18e89bf65d3ed2b3695cb78c0a`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and Chapter 9 Lemma 9.2, 37–48, plus the explicitly referenced Chapter 2.4, 88–104, byte-identical in current source.
- Context SHA256: Lemma 9.2 `aee8d91e89a5cc4af1300458df402c8185087fd2c3b94716dd5f8f9091e87768`; Chapter 2.4 `7c70e4250f022e37d83e06734c1eae9c88c8bbeb14899089b8383019a1a98cb7`.
- Existing dependency at fixed Git HEAD: `formalization/MathLibrary/HomologicalAlgebra/IntegerResolutions.lean`, SHA256 `5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898`.

## Mathematical scope

精确原题124–128、题解263–267、正文引理9.2第37–48行、引用的第二章2.4第88–104行在固定HEAD、独立数学审核R01树29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6及当前工作树字节一致。直接使用标准 Mathlib 的 CochainComplex.isKProjective_of_projective 与 IsKProjective.homotopyZero，boundedAcyclicContraction 对任意阿贝尔范畴、任意上界、逐次投射且无环的实际复形，取恒等箭头给出实际收缩同伦，不重复证明一般引理。额外的数学内容是构造短正合列对应的真正 ChainComplex.of 三项链，chain_acyclic 对所有自然数次数证明正合（两端满射/单射、中间短正合、尾项为零）；contraction_section 从次数零的实际同伦等式推出末箭头截面；反过来用标准 ShortComplex.Splitting.ofExactOfSection 恢复分裂的截面和收缩，splitHom 明确两个非零分量分别为截面0→1与收缩1→2，splitContraction 核验三次实际同伦等式和其余零项，得到精确 contractible_iff_section。已有 IntegerResolutions 提供任意 m 的实际整数短正合列及 not_projective_zmod；该依赖在固定HEAD字节一致，SHA256 5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898。由真正模范畴 retract.projective 得末箭头若有截面则 Z/m 投射，与已验证非投射性矛盾。于是每个 m≥2 的真正 three-term 链均无环而非可缩；cyclic_projective_terms 证明全部次数恰除零次外均投射，两个整数项自由及零项的投射实例符合题解。此前模2的特例已存在，新增结论是任意模数及真正一般短正合链的等价判据，不重复计模2或一般标准引理。仅登记本配对练习，不把依赖正文另计完成对象。

## Verification

All 17 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
