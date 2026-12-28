# Integer multiplication-four/six snake diagram

- Exact source: [books/homological-algebra/01_abelian_categories_and_exact_sequences.md:180–184](../../../books/homological-algebra/01_abelian_categories_and_exact_sequences.md#L180-L184), SHA256 `1597db18cd4e7c784ad539d52787046375b0e04ce03df71c1ad2c81e814c8702`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:21–33](../../../books/homological-algebra/SOLUTIONS.md#L21-L33), SHA256 `85e5c7b5704ea6e6bc9f80b5be5a096195298bff550a2c429e0bf033c323facc`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and context 104–126 byte-identical in current source.
- Context SHA256 `f2920a179a6c6cd3b0ae937da9e679e2ae9a5005c8b81a2b8641fc051f0d22d4`.

## Mathematical scope

精确原题180–184、题解21–33和蛇引理定义/代表元公式上下文104–126于固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。intMul/reduction/modMul 是实际整数模线性态射，integerExact、intMul6_injective、reduction6_surjective 复用已发布真实循环短正合列及标准结果，leftSquare/rightSquare 核证两个交换方块。Kw 是真实线性核，kernelClasses 枚举精确集合{0,3}，KwIso 复用一般 gcd 核同构为 ZMod2。rangeEvenClass 证乘四在 ZMod6 的像精确为{0,2,4}，rightCokernelExact 加 reduce62_surjective 证模二约化为真实余核。delta 是 Mathlib 的实际 SnakeLemma.δ′ 作用于全部已验证数据，而不是另造连接箭头；delta_of_lift 证任意提升的真实公式，delta_three 用具体提升3和6·2=4·3核证实际值[2]，delta_zero/delta_injective/delta_range 计算其全部像与单射性。iQ,pQ 是实际线性乘六（模四等价乘二）和模二约化，iQ_on_representatives/pQ_on_representatives 证明它们是余核诱导态射，unique 证明唯一性；iQ_ker、exact_delta_iQ、exact_iQ_pQ 逐元素核证正合，pQ_surjective 证末端。进一步 catSnake 是 Mathlib 的实际 ShortComplex.SnakeInput，采用真实 kernel/cokernel 短复形、真实纵向态射与核/余核泛性质；catKuZero/catKvZero 核证前二核为零，catKw/catQu/catQv/catQw 通过真实 categorical kernel/cokernel 泛性质建立对应坐标，其 fac 公式核证坐标与核包含、余核投影相容。catDelta_agrees 用真实范畴蛇引理的提升公式，证明真实 δ 在该坐标下就是具体 module snake δ；catIQ_agrees/catPQ_agrees 由真实范畴余核箭头交换和消去满态射证明实际下排两箭头就是 iQ/pQ。categorical_snake_exact 直接复用标准 Mathlib 真蛇引理正合。完整原题及答；不借有限维度替代连接计算。已发布依赖 HEAD/live SHA256一致：{'CyclicModules': 'd34baf1711deb5471c56b60011672febd11339b9549bfbafc68fd30f69f2ad6a', 'IntegerResolutions': '5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898'}。

## Verification

All 57 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
