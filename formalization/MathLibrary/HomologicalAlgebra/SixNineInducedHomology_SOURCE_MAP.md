# Actual homology map from P(6) to P(9)

- Exact source: [books/homological-algebra/02_chain_complexes_and_chain_homotopy.md:137–141](../../../books/homological-algebra/02_chain_complexes_and_chain_homotopy.md#L137-L141), SHA256 `2c4e964c16bb110dc6e4fb0df45ba1287f61c896dbcfcf08d272a49b0cf286dc`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:61–71](../../../books/homological-algebra/SOLUTIONS.md#L61-L71), SHA256 `71b22553874c1ed86f5eadddfdd42717475a5d0f39d8446043991b9d750d4577`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and relevant definitions 26–32 and 34–44 byte-identical in current source.
- Context SHA256: integral cyclic models `6d81c76d8e3fead20a1409490c530450c3dd3ba7c2a39d465ea3491fb3f2941e`, chain map definitions `5880cfa3b6d44b0c5803c22d996e2d9076c933ccb2fa15727c1207494023c3ad`.
- Existing independently verified dependency: `formalization/MathLibrary/HomologicalAlgebra/CyclicSixNineLifts.lean`, immutable WorkResult tree `fd7ccbac0fd2fb49f19d78277836319407274d77`, SHA256 `e59ff7c973b32c8481ac05d944dab8476c526c73c7cd4a02b506ee7848e7814a`. Transitive fixed HEAD dependency `formalization/MathLibrary/HomologicalAlgebra/IntegerResolutions.lean`, SHA256 `5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898`.

## Mathematical scope

精确原题137–141、题解61–71及定义上下文26–32、34–44在固定HEAD、独立数学审核R01树29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6及当前工作树逐字一致。既有已独立核验 Ch4.2 模块 CyclicSixNineLifts 的冻结WorkResult树 fd7ccbac0fd2fb49f19d78277836319407274d77 与当前文件SHA256 e59ff7c973b32c8481ac05d944dab8476c526c73c7cd4a02b506ee7848e7814a 一致；其实际链映射 liftFamily 0 在次数0、1分别乘3与乘2，已有 augMap_apply 证明增广商映射 [x]₆↦[3x]₉ 及链映射字面交换；不重复实现这些结论。其既有 IntegerResolutions 依赖在固定 HEAD SHA256 5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898 也逐字一致。H0 使用真正分解增广拟同构的实际 homologyMap 及单项复形同调同构识别真实零次同调。induced_coordinate 用真实 homologyMap_comp、增广链交换和单项复形同调自然性，严格证明诱导实际 H₀ 映射在这组同构下是 augMap。构造真实模同态 triple26/triple39/triple69、约化 red63/red93，用整数模的生成元证明 augMap_eq 与明确计算的乘三映射完全相同。kernel_classes 和 image_classes 穷尽有限模的实际类，分别恰为{0,3}和{0,3,6}；kernelFunctionExact/cokernelFunctionExact 连同真实单射/满射证明实际短复形正合。kernelIso/cokernelIso 用真实范畴核和余核泛性质证明核≅Z/2、余核≅Z/3且坐标严格为乘三的包含和模三约化；imageFactorization 是真实满态射模三约化和单态射乘三组成的 strong epi–mono 分解，使用实际 IsImage 泛性质得 imageIso≅Z/3 与包含公式。最后 inducedKernelIso、inducedCokernelIso 通过真正 kernel/cokernel.mapIso，inducedImageFactorization 经同一已证坐标交换，inducedImageIso 真正直接证明原始实际同调映射的范畴核、像、余核同构，而非只给中间坐标或集合基数。仅登记本独立配对练习；不重复登记4.2已完成的分解提升。

## Verification

All 38 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
