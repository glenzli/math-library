# Polynomial derived extension of scalars

- Exact source: [books/homological-algebra/11_derived_tensor_and_derived_hom.md:147–151](../../../books/homological-algebra/11_derived_tensor_and_derived_hom.md#L147-L151), SHA256 `dc54b7b3349a5aab94225f89099bb52e2ae8e1c1e4115d639f2aa4de4277e836`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:296–300](../../../books/homological-algebra/SOLUTIONS.md#L296-L300), SHA256 `6c8634ab6858c8b6125bfe0758cb79bcef1d3115b80cdffc7b57c17e44886a02`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and context 47–59 byte-identical in current source.
- Context SHA256 `1a7b45a7c34b03137b86c7470f52ffc328715f6376ab88ee908ad9143369b514`.

## Mathematical scope

精确原题147–151、题解296–300、定义/计算上下文47–59于固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。R=Polynomial k，S 是真实 R/(X) 商环，q 为商环的标准 algebraMap，F 是 Mathlib 真正 ModuleCat.extendScalars q: Mod_R→Mod_S（S⊗_R-），不是只在 R 线性层次计算。resolution 实际 ProjectiveResolution 来自已证短正合自由分解 polynomialCyclicSequence，resolution_d 核验真实 X^m 微分；projectiveCochain 通过真实 embeddingDownNat 将 homological n 放在上次数 -n，cochainAug_quasiIso 证增广到零次对象的实际拟同构，projectiveCochain_terms 与 support 证逐项投射且仅-1,0。q_X 和 q_Xpow 证 X 及其正次幂在商环中为零，extend_d_zero 以真实张量关系核证扩张标量后微分为零；modelNat_d_zero 核证其余各真微分也零。extendFree 是标准 AlgebraTensorModule.rid 给真正 S-线性同构 S⊗R ≅S；两项同构及高次为零，modelNat_homology 直接用真实短复形同调/循环同构而非仅报告 Tor 数值，HnegOne/Hzero/Hother 用 extendHomologyIso 计算整个整数次数真实上同调。directModel 是真正扩张标量 functor 施加在真实有界投射上链替代；其与计算模型由真实 modelComparison 链同构证明（实际各微分零，逐项标准同构/零对象）。ordinary 用实际左伴随保持余核，得普通扩张标量≅S；ordinary_aug_isIso 证真实基变换增广为零次项同构，不只是相同维数。derivedObject 是真实 Mathlib DerivedCategory.Q.obj，derivedObjectComparison 核验与直接扩张标量实际投射替代同构，derivedH0/derivedHnegOne/derivedHother 用真正导出范畴 cohomology functor 全次数计算。完全核验教材具体导出换底模型与答案；Mathlib 没有在此构造任意对象或无界情形的全局导出张量双函子，未声称全局 K-平坦性定理形式化。已发布依赖 HEAD/live SHA256一致：{'PolynomialCyclicTor': '35f10634a50e3f129dcc7e2c6ebf44b64f84b4b5bdb47a21b74a38a27744ac7f', 'IntegerResolutions': '5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898'}。

## Verification

All 40 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
