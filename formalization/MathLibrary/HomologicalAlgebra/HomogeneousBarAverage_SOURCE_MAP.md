# Direct homogeneous bar averaging

- Exact source: [books/homological-algebra/17_cohomology_transfer_and_double_cosets.md:78–82](../../../books/homological-algebra/17_cohomology_transfer_and_double_cosets.md#L78-L82), SHA256 `0e3929036b998ae589ad349c471bec8760975f1aa0cc3078c88012facda5a582`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:534–543](../../../books/homological-algebra/SOLUTIONS.md#L534-L543), SHA256 `a99000ed302ae90ee10207db8e0074505752f2c9ba6ac587f107f6044773e25a`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; complete marked blocks and mathematical contexts byte-identical in current source.
- Context 17:27–29 SHA256 `a1fd2cae4cb8a22d094effd3ba8e9910f690ca9fed9a2ab23aeca2f95681964d`; context 15:7–18 SHA256 `da3e07ff94f96c9560fb537e3d20ef12372102e23d9d7afac95fb9d3c4c8d06b`.

## Mathematical scope

精确原题78–82、题解534–543、相关推论27–29以及第15章齐次 Bar 复形定义7–18在固定HEAD、独立数学审核冻结 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前逐字一致。使用真实 Mathlib Rep.standardComplex/standardResolution，Pₙ为 (n+1) 元组实际自由基，basis_action 和 d_basis 核验实际对角作用、交替删除微分。prefixUnderlying 是前缀遍历全群的真有限和；prefix_equivariant 以左乘双射重新标号，给实际等变 prefixMap。delete_zero/delete_old 严证新首项和各旧项下标；d_prefix_one 证明删首项为恒等，其余正负号反转；prefix_identity 给任意正次数的实际等变链映射和为 |G| 倍恒等。无须假设基数在群环上可逆；scaleIso 只以真实系数上 nsmul 双射构造其线性逆，divide 的等变性由该双射单射性得出。C 是真实 Hom 上链复形，S 由前缀和预复合及系数逆后复合定义为实际线性映射，S_basis 精确核证每个元组的教材平均公式。delta 为真实微分；contraction 给任意正次任意上链 Sδ+δS=id，exact_positive 由此令闭链等于 δSF，逆向由实际 d²=0。使用实际 standardResolution 和 groupCohomologyIso 得全部正次真实上同调对象为零。一般交换系数环成立，integral_positive_cohomology_zero 明确专门化为任意有限群和 ℤ[G] 系数、实际 Nat.card 倍数双射的原题。完全不使用转移定理或以消失结论为假设。

## Verification

All 27 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom replay: no axioms outside propext, Classical.choice, Quot.sound. No placeholders; no dependency on a transfer proof. Only this module and the two source records are owned. No shared files, commit, or push.
