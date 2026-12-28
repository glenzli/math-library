# The actual strict cone shear isomorphism for homotopic maps

- Exact source: [books/homological-algebra/03_shifts_mapping_cones_and_long_exact_sequences.md:135–139](../../../books/homological-algebra/03_shifts_mapping_cones_and_long_exact_sequences.md#L135-L139), SHA256 `c7dad84a77188c482025227fc96f772c656cd00b77ca3000f1e7cd322c7d5104`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:97–101](../../../books/homological-algebra/SOLUTIONS.md#L97-L101), SHA256 `41f5af0fb85a672bcf3b9ff736fb76b5e099100e6863b3097fd61747f8f54d5d`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and Chapter 3 context 15–37 byte-identical in current source.
- Context SHA256: `659a25ba0a396877c0e477c84ae9c17d907000064b5d1f51a83795fae88deeb7`.

## Mathematical scope

精确原题135–139、题解97–101和第三章映射锥定义上下文15–37在固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。在任意预加性、有二元双积的范畴（包括原文所有阿贝尔范畴）中，使用真正 CochainComplex，源降次数 n 对应上次数 -n；h 是 Mathlib 真 Homotopy f g（f-g=d h+h d），不是假设任意映射。squareHomotopy 把给定 h 转为恒等侧边的同伦交换方块，并核验其各分量正好是原 h。shear 直接复用真正 Mathlib mappingCone.mapOfHomotopy（已保证是链映射）；本题的新增数学是 shear_inr 与 shear_inl 核验实际双积的两分量，shear_formula 用任意测试对象对应的双积分量 (x,y) 核验恰好 (x+h(y),y)。inverse_formula 对实际反向同伦 h.symm 严格核验 (x-h(y),y)。shear_comp_symm 与 shear_symm_comp 利用真实双积泛性质逐分量验证两个复合严格等于恒等链映射，不是同伦等价的弱结论；coneIso 构造两真实锥间的真正链同构。完整原题及配对答案。没有复刻已有的标准 mapOfHomotopy 链映射构造，证明的是指定公式、真逆与严格同构。仅依赖固定 Mathlib。

## Verification

All 12 (including two generated reassociation lemmas) named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
