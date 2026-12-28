# Negative shifted derived Hom vanishing: two actual proofs

- Exact source: [books/homological-algebra/10_triangles_truncations_and_cohomology.md:115–119](../../../books/homological-algebra/10_triangles_truncations_and_cohomology.md#L115-L119), SHA256 `478012dcfa419586089a3327559c728fae20b660b52945b6dae51f06ef0c45bc`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:288–292](../../../books/homological-algebra/SOLUTIONS.md#L288-L292), SHA256 `6aac9c5c475c2eb33c8c6a1b139072a8b52bf0c712d432225fd13e6fd65b30f3`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and Chapter 10 83–87, Chapter 9 37–57 and 99–106 byte-identical in current source.
- Context SHA256: orthogonality `2e9da7b57bd8bac48af632cf2b385f05cd2df794cdbac22636fe77a6ae837c28`, bounded-above projective complexes `864f6da58ad8ea8dcb043d4b3bbe84936a8aa207f0c3279ecda09b8b0281372a`, projective representatives `7ad4559299cb82527dddcf09c6dbd19c6d7934142b03ce7082ae178432450c30`.

## Mathematical scope

精确原题115–119、题解288–292，第十章正交上下文83–87，以及引用的第九章投射复形37–57、99–106在固定HEAD、独立数学审核R01树29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6和当前逐字一致。定义 sourceD 和 targetD 为 Mathlib 真正 DerivedCategory.singleFunctor 及实际移位函子，target 是真单项上链复形负移位。targetStrictGE/LE与targetOutside 核验其唯一可能非零次数为正次数 k，而非坐标模拟；targetIso 用真实 singleFunctorIsoCompQ 和 Q 的移位交换同构连接目标。第一证明 vanishing_tStructure 直接复用 Mathlib 标准 t-结构、移位和零态射正交性，不重复证明 t-结构公理。独立第二证明 chainMapZero 对任意实际仅在≤0可能非零的复形，逐次使用源或目标为零对象推出所有实际链映射为零；homotopyClassZero 通过真正链同伦商函子的满性传递；localizedClassZero 直接使用标准 K-projective 到真实导出局部化的态射双射，再由 quotientCompQhIso 得全部真实 DerivedCategory.Q 的对应态射为零，这条证明不使用标准 t-结构或第一证明。resolutionIso 是每个实际投射分解的 Mathlib 整数上次数扩展、真实拟同构增广 R.π' 的导出同构；vanishing_resolution 用这个同构和 targetIso 将真实原始态射转到逐次计算，再消去两个真同构。vanishing_enoughProjectives 用真正足够投射对象的所选分解推广到任意对象。moduleExercise_tStructure 与 moduleExercise_resolution 分别把两种独立证法逐字专门化到任意环上的两个实际模、k=1，断言真实导出 Hom 类型为 Subsingleton（且存在零态射），完整匹配原题。一般 k>0 也实际证明。不是仅登记 Mathlib 已有正交定理；新增的是题解要求的独立逐次链映射及真实局部化证法和精确模类别的同一命题。仅 pinned Mathlib，无额外仓库依赖；不计上下文其他结论。

## Verification

All 17 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
