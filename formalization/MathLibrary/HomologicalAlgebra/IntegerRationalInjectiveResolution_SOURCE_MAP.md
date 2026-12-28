# The rational injective resolution of Z and its actual Hom complex

- Exact source: [books/homological-algebra/04_projective_and_injective_resolutions.md:124–128](../../../books/homological-algebra/04_projective_and_injective_resolutions.md#L124-L128), SHA256 `5a782556880a4fc5c34425e1563944a2532a2d8a1496a77d43a57b23c772cd52`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:123–127](../../../books/homological-algebra/SOLUTIONS.md#L123-L127), SHA256 `810acb1524ab0683c673ed60302603d693785fbe1759abc6c228a2bb1892f284`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and Chapter 4 context 5–32 byte-identical in current source.
- Context SHA256: `bda2914042116dbd87cf2c49804770c587a329a0395d38a92888f942f8d006ea`.

## Mathematical scope

精确原题124–128、题解123–127和第四章内射定义/可除性上下文5–32在固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。复用同路已冻结真实短正合列 Z→Q→Q/Z（WorkResult math1228-homological-rational-circle-flat-dimension-lean-verified，精确树与当前源一致），augmentationExact、inclusion_apply、quotient_apply 核对其确实是整数自然包含和有理圆商映射；rationalInjective、rationalCircleInjective 直接复用 Mathlib 可除群内射及已发布圆群内射结论。K 是实际两项上链复形、K_d 核证商映射，K_outside 核证其余次数零；inc 为真单项复形到 K 的增广、inc_zero 即自然包含。injectiveResolution 构造真正 Mathlib InjectiveResolution Z：逐次对象确为内射，增广实际拟同构用真正短正合列与其余项零且商满射证明。对每个正整数 m（非零自然数；源语义的有限循环模），F 是实际 linearCoyoneda ℤ Hom(Z/m,-)，HomComplex 是其真实作用于上述内射分解；hom_d_apply 核证真微分由商映射后复合。rationalHom_zero 由循环模 Hom 的取1同构及 Q 无非零 m 挠元证明任意 Hom 到 Q 为零，homDegreeZero 核证真实零次项为零。homDegreeOne 是实际一次 Hom 到 Q/Z 经取1的整数线性同构到真正 m 挠子群，homDegreeOne_value/mem 核验值和挠条件；homOutside 证明其余各次零，homDifferentialZero 证明所有实际微分零。额外核证实际 Hom 复形的其他次数上同调零和一次上同调同构到该真实挠子群。完整原题及配对题解，不声称处理 m=0 或重证一般内射判据。依赖固定HEAD或已释放immutable tree/current SHA256一致：{'FlatModules': 'a837af486c9ac5dfe572754df61c5762ae30d77b76b7017d1774933bf52d9e0b', 'IntegerResolutions': '5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898', 'CyclicModules': 'd34baf1711deb5471c56b60011672febd11339b9549bfbafc68fd30f69f2ad6a', 'CyclicInjectiveResolution': 'd640766efd3eedfa1f24a466da0b300bfdd88013731f2b2460f8185121133216', 'RationalCircleFlatDimension frozen WorkResult math1228-homological-rational-circle-flat-dimension-lean-verified tree bbf21916121b42b0d36d0313a3d1fe024f581bd9': 'a4e246b426914edcef21811d1e55fce5e22d68b253981ab35b23b276955be535'}。

## Verification

All 32 public named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
