# Infinite rank free module is not compact in the derived category

- Exact source: [books/homological-algebra/14_homotopy_colimits_and_compactness.md:136–140](../../../books/homological-algebra/14_homotopy_colimits_and_compactness.md#L136-L140), SHA256 `6a6b0288f0133f9df3bc4e441af7ff30333ea56148517a95b44b311b80014b3b`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:390–394](../../../books/homological-algebra/SOLUTIONS.md#L390-L394), SHA256 `0ecff7300dc99c79d6231079e350985da68b8e85bfa26155ef5d21becf5ed40e`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; complete marked blocks and specifically relevant context byte-identical.
- Context SHA256: 7–26 `788c8688e8b51cb08ef4c1bb912f22dd9ceb396e98075b2d8a70f002b05ca3f9`, 88–99 `e8b7d312e6845c33a73f18d3745e77a6c53f6c87ac3422561026a571698a1f6d`.

## Mathematical scope

原题136–140、题解390–394及相关上下文7–26、88–99在固定 HEAD、独立数学审核 R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前工作树逐字一致。依赖独立验收的 NilpotentShiftTelescope（树 1b7ce0298d21575b7ddbeae6d4a3496af02f4ffe，SHA256 9ae908814f817b264384e15ef06f0ef6fa0e2d2b4d6dc5273da2118f56b967fd，活树与冻结逐字一致）中的真实复形逐次余积、包含和直和映射；其余直接复用 pinned Mathlib。给任意同宇宙含幺非零交换环 R，layer n 是真实 R[0]，total 是逐次余积复形。totalZero 利用实际离散函子与 ModuleCat.coprodIsoDirectSum 给出次数零项同构到真实有限支撑无穷秩自由模；其余次数是真实零对象，全部微分为零。totalIsoSingle 给实际复形同构 total ≅ (⊕ₙ R)[0]。通过真实自由模投射性、其他零项及有界性，layerKProjective 与 totalKProjective 证明全部这些实际复形 K-projective。sumHomotopy 对任意实际逐次复形余积，把各分量实际链同伦的各次态射以余积泛性质粘合；直接验证形状零条件和链同伦恒等式。由 Mathlib 实际 K-projective 的 Qh 态射双射，任意目标的真实导出态射都有链映射代表；derivedDesc_exists 选择相应目标复形的代表并粘合各层真实链映射，证明导出余积存在的因子分解。derivedHom_ext 从每层导出态射相等推出真实链同伦，把链同伦粘合后推出整体导出态射相等，故 derivedIsColimit 是实际 DerivedCategory 中真正 Cofan 的余积泛性质见证，并非假设局部化保任意余积。derivedTotalIsoSingle 和 derivedLayerIsoSingle 识别为原题字面对象 F 及 R[0]。定义真实投影为逐次直和同态，逐层与包含复合等于相同指标恒等、异指标零，且此关系在真实导出范畴仍成立。cofanComparison 是原题自然同态，对真实有限支撑 Hom 直和逐项后合实际包含；comparison_projection 由直和归纳、实际包含投影公式和 Hom 的加性，严格证明任意此种有限支撑族的像在第 m 坐标等于该族自身第 m 项。derivedLayer_id_ne_zero 通过已存在全忠实的 DerivedCategory.singleFunctor 识别单位非零（若单位模恒等为零，求值1得到1=0）。由此每个真实投影非零。对任意有限支撑族 x，存在 n 不在 x.support，若 comparison x 是总对象恒等，则在 n 投影是0，与该真实投影非零矛盾；identity_not_in_range 精确给出原题要求，comparison_not_surjective 给自然映射不满。CountablyCompact 是标准紧性的可数族必要情形，要求所有具有实际余积的可数族自然映射双射。total_not_compact 直接反例否定该性质；literalF_not_compact 经真实同构单独证明原题字面 F 不满足这一必要性质。源题与题解完整，不冒认一般完美复形紧性或任意导出余积比较。

## Verification

All 44 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
