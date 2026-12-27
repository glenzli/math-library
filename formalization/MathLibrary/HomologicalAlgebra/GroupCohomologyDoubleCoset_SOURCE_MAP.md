# 真正群上同调转移的双陪集公式

来源：《同调代数》第 17 章 [第 17.2 节](../../../books/homological-algebra/17_cohomology_transfer_and_double_cosets.md)，定理 17.3（双陪集公式），固定修订 dea445f3a2bc0b0ee7af880891724509c0231dc1 的 39–52 行。章 SHA256 6ab9ff5dd87015618303e32ea1418d1fe81b560540e677e75e8bd87da08fae33，与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）及当前工作树字节完全一致。

[Lean 源码](GroupCohomologyDoubleCoset.lean) · [局部来源索引](GroupCohomologyDoubleCoset_SOURCE_INDEX.jsonl)

## 定理 17.3：完整证明

- 任意小群 G、任意两个子群 H、K，唯一有限性是实际左陪集集合 G/K 有限；H 可以是无限指数的非正规子群。系数为任意交换环 k 的真正 G 线性表示 A，含教材 ℤ[G]-模。intersectionAt 是 H 在实际商 tK 处的稳定子，intersectionAt_mem 严格验证其成员满足 t⁻¹ h t∈K，即 H∩tKt⁻¹。Mathlib 的实际 orbit-stabilizer 等价证明每个 H/交子群有限。
- conjugate 构造真实交子群等变 cochain t·a(t⁻¹p)，明确包含系数之 t 的作用；conjugateLinear、conjugate_precomp 证明线性及对真实 G 线性映射预复合自然性。conjugate_cosetTerm 精确验证小转移中 h 的实际项与大转移中 htK 的对应项完全相同。
- DoubleCosets 是实际 H 在 G/K 上的轨道商。orbitPartition 直接复用真正 Mathlib 轨道分割等价，对任意真实代表函数把 G/K 分为实际 H/交子群不交并，orbitPartition_symm_mk 验证其逆将该项送回 htK。orbitSummand 为已独立验收的真实 [GroupCohomologyTransfer](GroupCohomologyTransfer.lean)（WorkResult 树 031c14bb9e01869f478d6c40ff087030c2c1b1c5）对各实际交子群的转移；double_coset_formula 以实际有限集合双射、各对应项相等和 Sigma 求和证明原文的精确等式，而非用缩写把左右两式定义成相同对象。
- 对任意真实 Rep 链复形，conjugateCochains 是验证微分交换的实际 cochain map；orbitSummandCochains 为它与真正小 transfer 的复合；doubleCosetSumCochains 是真共链映射的有限和。double_coset_formula_cochains 证明完整共链映射等式；double_coset_formula_homology 利用实际 homologyFunctor 的加性证明全部度数的真实 categorical homology 同式。
- groupConjugation、groupOrbitSummand、groupDoubleCosetSum 用真实 groupCohomologyIso 与实际限制后的投射分解构造真实 Mathlib Hⁿ 上的各项；groupOrbitSummand_homology 验证与各真实同调复合相容；group_double_coset_formula 给真正 Hⁿ 对象全部度数式 (17.3)，允许任意合法代表。conjugate_natural 使用实际链比较映射，groupConjugation_independent 复用已核验真实同调比较自然性并逐两层限制验证增广相容，从而证明共轭项及 groupOrbitSummand_independent 与选取哪一条投射分解无关；groupDoubleCosetSum_representatives_independent 验证轨道代表选择不改变真映射。

使用 Mathlib 已有的真轨道/稳定子结构以及上一批真实 transfer，不重复复写；本双陪集桥接为独立数学增量。不计后续正规子群特殊公式与习题。未改旧模块、共享入口、教材或题解。小类型范围与 Mathlib 实际群上同调一致，所有索引声明只用标准公理。
