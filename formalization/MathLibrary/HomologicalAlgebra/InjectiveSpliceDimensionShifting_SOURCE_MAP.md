# Genuine right-derived dimension shifts by splicing injective resolutions

- Exact source: [books/homological-algebra/05_derived_functors.md:116–120](../../../books/homological-algebra/05_derived_functors.md#L116-L120), SHA256 `d4c0d6ba0735f920cd26337a055b12a3ed2922a769440aed2383b8211a7e42c8`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:137–141](../../../books/homological-algebra/SOLUTIONS.md#L137-L141), SHA256 `c212c8d3efee20db189c0e55717f8402af5f7090c04e72401b3216596ca2bc87`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and specifically relevant definitions 7, 9, 17–23, 25–31 and dimension shift 60 byte-identical in current source. Broader unrelated context is not covered.
- Context SHA256: 7–7 `21d34299699f1b9d212b07587000aed6879611f2e1ec804b98ae230630228266`, 9–9 `e1742b01456ea7d87ce4b8d938b41132aefee630228ed697828137ed3853b5f9`, 17–23 `5ee902808446e2846645de77f00ae4b3df67bf8e49ed33acde1477a233e2888a`, 25–31 `bfda7f8c35e0694f38c34508a3b818e16eca7c7f8fc717cd560ee6270df48917`, 60–60 `512a211a8f0bef613f0dd7f511f893dc3a8035bbf16c2e9157b5ff2b92cb7249`.

## Mathematical scope

精确原题116–120、题解137–141与本证明直接相关的左正合及加性定义7、9，右导出定义17–23，零次及比较25–31和维数平移60，在固定HEAD、独立数学审核R01树29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6和当前工作树逐字一致。更广上下文有审校字节差异，不作为本项依据、不处理。整个形式化仅使用 pinned Mathlib，无其他仓库依赖。给定真实短正合列 S:0→X→I→Q→0 和 Q 的任意实际 InjectiveResolution R，prepended 用标准 CochainComplex.augment 将 I 放在零次，其后用真实箭头 I→Q→R⁰ 拼接。initialExact/nextExact 通过真实短复形态射与单、满态射比较严格证明增广处和第一接缝处正合，prepended_exact_succ 证明全部正次数正合；augmentation 是真实从单集中X到拼接复形的链映射，零次分量严格原包含。spliceResolution 逐次证明所有项内射，增广是实际拟同构，故不是假设存在的分解。shiftHigher 使用真正 Mathlib rightDerived 与这份实际分解的比较同构，映射后短复形在正次数的精确同构得到每个 i≥0 的 R^(i+2)G(X)≅R^(i+1)G(Q)；不假设一般长正合列。mappedKernel 用真正左正合性所等价的有限极限保持，确认 G(Q) 为映射后第一接缝微分的真实核；boundaryIntoMappedCycles 通过实际核唯一性证明进入该核的边界严格为 G(I)→G(Q)。mappedFirstHomologyData 构造真实左同调数据，余核经实际泛性质证明就是 cokernel(G(S.g))，firstDerivedCokernel 得真实 R¹G(X) 的该余核公式。最后 exerciseR2 将第一条短正合列的真实 R²→R¹ 维数平移与第二列实际 R¹→cokernel 比较复合；exerciseR3 将真实 R³→R²→R¹ 两次平移复合。两列共享 Q 以实际对象同构参数 e 处理，涵盖对象自同一的原题。exerciseR2_of_leftExact 直接使用标准 Mathlib 左正合定义等价性，从原题逐短正合列左正合的精确假设推出所需 PreservesFiniteLimits，不加更强假设。完整题答、真实导出对象而非自定义替代；通过直接分解计算实现所需结论，不声称建立整个一般长正合列或它的自然性，也不重计相关正文定理。

## Verification

All 27 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
