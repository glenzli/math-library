# Right-derived Hom via the actual cyclic injective resolution

- Exact source: [books/homological-algebra/05_derived_functors.md:122–126](../../../books/homological-algebra/05_derived_functors.md#L122-L126), SHA256 `b2683afecf7bd5360ba735c28f6dd5d023a6959dc69dc45bb878d6e7a0dcde34`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:143–147](../../../books/homological-algebra/SOLUTIONS.md#L143-L147), SHA256 `0ed5b9ff67eb74901f34d2485e42431d78136323759b3f882c56012610ffc3c3`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and Chapter 5 context 85–93 byte-identical in current source.
- Context SHA256: `b281f08294fa7b46f161bada3ea99645684a46f170618f85a9b65c2ed89f0964`.

## Mathematical scope

精确原题122–126、题解143–147和第五章上下文85–93在固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。对正自然数 m,n，直接复用已发布真实有理圆内射分解 rationalCyclicInjectiveResolution n hn；I_inc 与 inclusion_apply 核验实际增广确实送 [a]_n 到 [a/n]（取a=1是原文生成元），torsion_sequence_exact 核验实际首箭头像为乘n核、后箭头满且首箭头单，I_d 核验真微分是乘n，I_outside 核验其他项零。cyclicTorsion 利用实际短正合列核/像、单射性构造 ZModm 到实际有理圆 m 挠子群的加法同构，cyclicTorsion_apply 核对其真实代表。F 是实际 linearCoyoneda Hom(Z/m,-)，HomComplex 是其实际作用于 I 的上链复形；eval 是 Hom 到挠群的真取1同构，eval_apply 核对指定坐标，coord₀/coord₁ 把两真实 Hom 项分别识别为 ZModm。homD_apply 与 homD_coord 证明真实微分在上述坐标中严格是乘n。homH1Cokernel 沿真实 opcycles 与 homologyι（因下一项零）以及真实余核映射同构得到实际度一同调对应乘n余核。homH1Gcd 复用已发布整数模乘法余核 gcd 同构并交换 gcd 次序，结论为 ZMod gcd(m,n)。rightDerivedOneGcd 沿标准真实 InjectiveResolution.isoRightDerivedObj 比较证明真正 R^1 F(Z/n) 同构该模。完整原题与配对题解；不重复已发布从第一变量投射分解得到的 Ext_gcd，明确实际右导出函子的第二变量内射分解计算。仅标准公理及固定已发布依赖，HEAD/live SHA256一致：{'FlatModules': 'a837af486c9ac5dfe572754df61c5762ae30d77b76b7017d1774933bf52d9e0b', 'IntegerResolutions': '5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898', 'CyclicModules': 'd34baf1711deb5471c56b60011672febd11339b9549bfbafc68fd30f69f2ad6a', 'CyclicInjectiveResolution': 'd640766efd3eedfa1f24a466da0b300bfdd88013731f2b2460f8185121133216'}。

## Verification

All 27 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
