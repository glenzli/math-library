# Actual cyclic short exact row and its coprime splitting criterion

- Exact source: [books/homological-algebra/01_abelian_categories_and_exact_sequences.md:168–172](../../../books/homological-algebra/01_abelian_categories_and_exact_sequences.md#L168-L172), SHA256 `ab0dca6c1479658dc9e1bedb7697a0b7ca746912bac19c6eccd294bc3a545492`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:5–11](../../../books/homological-algebra/SOLUTIONS.md#L5-L11), SHA256 `22231d0f3498860461ab98e11a25ec251c8b0a97a67719a2d63037a57bf69751`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and definitions 24–31 and 68–70 byte-identical in current source.
- Context SHA256: exactness `304467ee2eb66dbfb54a9d3e48906a42ab38ada41e00bb199aa477449176daf5`, categorical exactness `8b08eda08dea53422045e93a45b92dc5650166782f45afd93055a265170cc9e3`.
- Existing dependency at fixed Git HEAD: `formalization/MathLibrary/HomologicalAlgebra/IntegerResolutions.lean`, SHA256 `5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898`.

## Mathematical scope

精确原题168–172、题解5–11及第一章正合定义24–31/68–70在固定HEAD、独立数学审核R01树29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6及当前工作树逐字一致。复用固定HEAD已有整数循环短正合列与乘法约化的真实箭头，IntegerResolutions 的SHA256 5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898 与当前一致。scaledZero 验证任意乘法代表公式消去源关系，scaled 通过已知真实余核泛性质下降得到实际模同态，scaled_representative 核对每个整数代表值。对任意正模数 m,n 构造实际 incl：[x]_m→[nx]_mn 及 reduction：[y]_mn→[y]_n；incl_zero_iff/ incl_injective 通过整除关系和 n≠0消去乘数证明单射，reduction_surj 使用真实约化满射，rowExact 直接用代表整除证明真实中间像等于核；shortExact 构造真实 ShortComplex.ShortExact 证明全部端点和中间正合。sectionCandidate 给出任意整数 a 的真正模同态 [y]_n→[ma y]_mn，section_from_bezout 由 Bézout 等式 ma+nb=1 严格证明右逆。反向 coprime_of_section 对任意实际右逆在1处取代表 z，真实 n-挠关系迫使 mn|nz，消去非零 n 得 z=ma；右逆要求 z≡1 mod n，构成真实 Bézout 证据，故 section_iff_coprime 完整证明可分裂充要条件。专门化原题 m=3,n=2,a=1，实际 concreteRow 的两个真实箭头精确为乘2和模2约化，concreteShortExact 为真正短正合列，concrete_kernel_classes 和 concrete_image_classes 确认核和像严格同为{0,2,4}；具体右逆的整数代表值是[3y]，concrete_right_inverse 用3−2=1验证真正复合恒等，concreteSplitting 用标准 ShortComplex.Splitting.ofExactOfSection 取得实际分裂结构。一般互素分裂判据为超出原题的严格数学增益，未额外登记源对象；不重复此前整数到循环的自由分解或不同循环同态的计算。仅计本完整配对练习。

## Verification

All 32 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
