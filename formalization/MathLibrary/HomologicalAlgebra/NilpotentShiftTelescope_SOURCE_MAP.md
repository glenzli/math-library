# Nilpotent shift and cohomologically zero telescope

- Exact source: [books/homological-algebra/14_homotopy_colimits_and_compactness.md:124–128](../../../books/homological-algebra/14_homotopy_colimits_and_compactness.md#L124-L128), SHA256 `7e3c2c16012b23497566bb36ab682e48cb132926c0a436abe4c324b28aea7e37`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:374–380](../../../books/homological-algebra/SOLUTIONS.md#L374-L380), SHA256 `3ccf1f7c8b73f27a231a56e4c2c68d18d41500152ed2a9100385fea79db31486`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; complete marked blocks and specifically relevant context byte-identical.
- Context SHA256: 7–15 `bbd24aa4ff84d93a659acd62ccc9db75a31b2c7e7a104652c375fe5c74ece1dd`, 34–38 `d4238776935c9bc0ea7117658658c7c3aa3b2ff239a77afc8feb91778eeeb55d`, 40–52 `1eb25fc92f0af385feb9ee89f23498c4092586767f9525bc577f4f4ce9783914`.

## Mathematical scope

原题124–128、题解374–380、直接相关上下文7–15、34–38、40–52，在固定 HEAD、独立数学审核 R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前工作树逐字一致。仅依赖 pinned Mathlib，无仓库前置。任意同宇宙含幺交换环 R 的任意 Z-上链复形序列 X_n 与真实链映射 v_n（无有界、有限生成等额外限制）。family 用实际 Discrete ℕ→ModuleCat_R 的函子范畴组成真实上链复形，逐次 colim 定义 sumComplex；inclusion、sumDesc、inclusion_desc、sum_hom_ext、sumIsColimit 直接证成这就是复形范畴真实逐次直和的泛性质。shift 由逐项 v_n 后包含到 n+1 的实际态射组成，shift_inclusion 及 shift_power_inclusion 严格证明每次复合沿 n→n+m 项；若全部长度 m 的相邻复合为零，则 shift_nilpotent 由所有包含联合决定态射得到 σ^m=0。difference=1−σ 在实际 End(S) 里，用 geometricInverse=∑_{i<m}σ^i 与两个真实有限等比和乘积恒等式构造 differenceIso，确证复形范畴中可逆。telescope 是实际 Mathlib mappingCone(difference)，telescopeIsoIdentityCone 由真实交换方块和可逆态射构造两个实际锥映射且逐项证互逆；telescopeContraction 将标准真实 identity cone 的零同伦通过此实际锥同构运输，直接给出 Homotopy(id,0)，不是只证明无环。第二问不假定链映射为零：familyMap 由所有相邻实际 v_n 组成复形值离散函子间的链映射；sumMap 为实际 colim 取值，shift_factor 证 shift 等于该映射与真实 reindex 复合。mappedHomology_zero_iff 由 Mathlib 保同调函子的自然同构精确识别映射后同调箭头。evaluation 在阿贝尔函子范畴保同调，故所有 H(v_n)=0 导致 familyMap 的实际同调自然变换为零；用已证明的 ModuleCat AB4（离散余极限正合）得真实 sumMap 的同调箭头为零，故 H(σ)=0、H(1−σ)=1。最后通过 Mathlib DerivedCategory 中实际 mappingCone 的标准区别三角及真实上同调长正合列：两相邻次数首箭头均为同构，第二箭头和连接箭头为零，正合性给出第三对象同调零；由 homologyFunctorFactors 真实比较得 telescope 所有次数同调零，即实际 Acyclic。对“不推出 σ 链层幂零”的界限另给出具体实际反例：整数模次数0单集的 identity cone 非零（其0次项非零）但具有实际收缩；取每层同一复形及恒等转移，所有 H(v_n)=0，而对任意 m，若 σ^m=0 会由包含公式和恒等折叠推出该非零复形 id=0，矛盾。完整原题、两个不同条件下的确切结论及边界；不冒认更广的普遍望远镜与直极限比较、紧性或导出余积一般定理。

## Verification

All 45 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
