# Exactness from actual first left-derived vanishing

- Exact source: [books/homological-algebra/05_derived_functors.md:110–114](../../../books/homological-algebra/05_derived_functors.md#L110-L114), SHA256 `b5c42f530f4c9a40e6c313cee475f5557cbe736daa518faacce116a9139bb892`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:131–135](../../../books/homological-algebra/SOLUTIONS.md#L131-L135), SHA256 `9cd36807e02f3610ee2e177684a4967b06ff43b41e15e51b6004c762082ef179`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and specifically relevant context 7, 9, 13–16, 25–31 byte-identical in current source. Broader unrelated context is not covered.
- Context SHA256: 7–7 `21d34299699f1b9d212b07587000aed6879611f2e1ec804b98ae230630228266`, 9–9 `e1742b01456ea7d87ce4b8d938b41132aefee630228ed697828137ed3853b5f9`, 13–16 `eb69b874d26c2b57f2e82906d3f587f76fd988a86972b06197e8321a1665a49d`, 25–31 `bfda7f8c35e0694f38c34508a3b818e16eca7c7f8fc717cd560ee6270df48917`.

## Mathematical scope

原题110–114、题解131–135，以及相关定义/性质7、9、13–16、25–31，在固定 HEAD、独立数学审校 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 与当前工作树逐字一致。其他上下文差异不作为此次依据、不触碰。直接复用真正 Mathlib ProjectiveResolution、Functor.leftDerived、正合短复形与任意阿贝尔范畴的 epi refinement。给定 C 的任意真实投射分解 P，relationObject 为 P⁰→C 的真实核，relationPresentation 为 P¹→该核的实际满射，利用正合性及任意态射满态修正严格证明满性及 d₂₁ 后为零。mappedResolution_exact_one 用 Mathlib 真实导出值同构把 L₁F(C)=0 变成 F(P) 一次正合。mappedRelation_mono 通过映射后 relationPresentation 的满性和真实 F(P) 一次正合，连续两次满态修正严格证明 F(ker(P⁰→C)→P⁰) 单；所有态射均为实际分类箭头。任意短正合列 S:0→A→B→C→0，projectiveLift 用实际 P⁰ 投射性将增广提升至 B，relationLift 沿 A→B 的真实核泛性质定义。relationPullback 通过实际泛性质证明 K→A、K→P⁰、A→B、P⁰→B 构成真正拉回。将 K→A 与 K→P⁰ 推出，presentationComparison 是该推出到 B 的标准比较箭头；由真实拉回和 A→B 单证明比较单态，另由增广满态的修正、差因子经 A→B 证明比较满态，故为实际同构。右正合 F 等价于保持有限余极限，因而保持该实际推出；映射 K→P⁰ 为单即推出中 F(A)→F(pushout) 为单，再合成实际 F(比较同构)，确证 F(A)→F(B) 单。最终 exact_of_firstDerived_zero 从原题右正合短列条件（而非额外更强假设）以及所有对象实际 L₁F 为零，推出所有真实短正合列的像短正合，完整原题及答案结论。证明为直接投射分解与推出的替代证明，不声称建立整个一般长正合列或其连接态射，不重复计正文一般定理。仅用 pinned Mathlib，无其他仓库依赖。

## Verification

All 23 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
