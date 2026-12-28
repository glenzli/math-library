# Concrete nonlifting and epimorphic local lift

- Exact source: [books/homological-algebra/01_abelian_categories_and_exact_sequences.md:186–190](../../../books/homological-algebra/01_abelian_categories_and_exact_sequences.md#L186-L190), SHA256 `453ee230ffd0f6b69d5127254990598239361aee5f5d77cb73a8a01ef2743f7f`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:35–39](../../../books/homological-algebra/SOLUTIONS.md#L35-L39), SHA256 `cce979a8f5a340b3d5f8cb3561db7297c1ff93b38f95926347832bf30a024347`.
- Fixed Git revision: `b0907783d84a795b99a75b3dfad843a59c6fa35a`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; complete marked blocks and specifically relevant context byte-identical.
- Published direct/transitive project dependencies, verified byte-identical in fixed revision, current revision and working tree: IntegerResolutions `5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898`, CyclicModules `d34baf1711deb5471c56b60011672febd11339b9549bfbafc68fd30f69f2ad6a`.

## Mathematical scope

原题186–190和题解35–39在固定 HEAD、独立数学审核 R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前工作树逐字一致。实际 Z、B 是 ModuleCat ℤ 中的 ℤ 和 ZMod 2；reduction 为既有循环整数短正合列的实际约化箭头。reduction_epi 直接复用该短正合列的满态射。all_hom_zero 复用已证明的 zmod_hom_torsion 整数模态射坐标：任意 B→Z 真实模态射的坐标满足2乘坐标为0，由整数无2扭结推得该坐标为零，再由加性同构单射性得原态射为零。identity_has_no_lift 消去假定在实际模范畴中的提升 y，使零态射等于单位，评价于 ZMod 2 的 1 得矛盾。epi_local_identity_lift 给出实际 e=p 满态射与 h=id_Z，使 h≫p=e≫id_B。complete_exercise 联立不存在全局提升与确切换基后的存在提升，完整实现原题及配对答案；不重复一般 epi-local lifting 引理。

## Verification

All 8 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
