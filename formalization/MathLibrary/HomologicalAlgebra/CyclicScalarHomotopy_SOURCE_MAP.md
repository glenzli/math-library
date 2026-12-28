# Scalar chain homotopy and the actual endomorphism ring of a cyclic resolution

- Exact source: [books/homological-algebra/02_chain_complexes_and_chain_homotopy.md:131–135](../../../books/homological-algebra/02_chain_complexes_and_chain_homotopy.md#L131-L135), SHA256 `694db0d8aae047a7e890821774eb7c90725fcf269dbe91b5f4fe3409d04932d9`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:55–59](../../../books/homological-algebra/SOLUTIONS.md#L55-L59), SHA256 `77a6424f71dbdd7e7484f5ad1b38141a366630b7b4f9b3d596bd946efa5f4d37`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and relevant 26–32, 55–65 and 82 byte-identical in current source.
- Context SHA256: cyclic model `6d81c76d8e3fead20a1409490c530450c3dd3ba7c2a39d465ea3491fb3f2941e`, homotopy definition `1ddd7d18d1546d36a6a191d247c201228a2a7193601142facaba0079d0901fde`, explicit scalar homotopy `39bc16919f2a38eb5a21558e79e1825a7db3f68fad0c9e5d49e1cd96101f8a9b`.
- Existing independently verified dependency: `formalization/MathLibrary/HomologicalAlgebra/CyclicSixNineLifts.lean`, immutable WorkResult tree `fd7ccbac0fd2fb49f19d78277836319407274d77`, SHA256 `e59ff7c973b32c8481ac05d944dab8476c526c73c7cd4a02b506ee7848e7814a`. Transitive fixed HEAD dependency `formalization/MathLibrary/HomologicalAlgebra/IntegerResolutions.lean`, SHA256 `5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898`.

## Mathematical scope

精确原题131–135、题解55–59及实际定义上下文26–32、55–65、82在固定HEAD、独立数学审核R01树29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6和当前逐字一致。复用既有已独立核验 Ch4.2 CyclicSixNineLifts 的真实任意 m≠0 两项自由分解 P，冻结WorkResult树 fd7ccbac0fd2fb49f19d78277836319407274d77 文件 SHA256 e59ff7c973b32c8481ac05d944dab8476c526c73c7cd4a02b506ee7848e7814a 与当前一致，间接依赖 IntegerResolutions 固定HEAD SHA256 5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898 一致。scalar 是真正链复形上的标量乘恒等链映射，其真实0、1次分量严格均为乘 a；homotopyComponent 只在0→1取乘 k，其他全为零。scalarHomotopy 对 a−b=mk 构造真实 Homotopy，并逐次证明0、1次方程以及其余次数零项；homotopyCoefficient 从任意实际同伦的次数零方程求值1导出 a−b=m h₀(1)，homotopyUniqueComponent 逐次严格证明其余所有分量为零，由此得 scalar_homotopic_iff，完全对应原题答。进一步 all_endomorphisms 对任意真实链自映射，从实际链条件和 m≠0 消去乘数证明两整数乘法系数相等，故所有实际自映射恰由统一标量给出。classMap 经过真正 HomotopyCategory.quotient 进入实际同伦态射群；classMap_kernel 确定其核严格为理想(m)，classMap_surjective 通过真正同伦商映射满性。residueIso 由标准整数理想商与线性商核同构构造真同伦自映射类群≃ZMod m，并给任意整数代表元的精确公式。scalar_comp 证明真实链映射的复合乘法；endRingIso 对实际同伦范畴 End 对象构造环同构 ZMod m≃+*End_K(P(m))，保持实际复合和加法。适用所有 m≠0的自然数，尤其原题 m≥2；不涉及 m=0。新对象是同一任意模数的真实标量链自同伦及全自同态环，非先前固定不同模数提升或相邻移位态射。仅登记一个完整配对练习，不计正文其他定理。

## Verification

All 24 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
