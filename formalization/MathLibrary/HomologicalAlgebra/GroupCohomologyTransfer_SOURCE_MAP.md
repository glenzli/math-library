# 有限指数群上同调转移的同一分解构造

来源：《同调代数》第 17 章 [17.1 节](../../../books/homological-algebra/17_cohomology_transfer_and_double_cosets.md)，命题 17.1（转移是上链映射），固定修订 c054a935b1d31b3c45e97503351592a1e770677e 的 18–25 行。章 SHA256 6ab9ff5dd87015618303e32ea1418d1fe81b560540e677e75e8bd87da08fae33，与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）及当前工作树字节一致。无稳定锚，固定精确源区间。

[Lean 源码](GroupCohomologyTransfer.lean) · [局部来源索引](GroupCohomologyTransfer_SOURCE_INDEX.jsonl)

## 命题 17.1：完整证明

- 任意小群 G、任意有限指数子群 K（实际左陪集集合 G⧸K 的 Fintype）、交换系数环 k 及任意真正 k 线性 G 表示 A，含原教材 k=ℤ。对任意真正 K 线性 intertwining morphism a，termValue 是原式 t·a(t⁻¹p) 的实际线性表示运算；termValue_right_mul 验证替换 t↦tk 的不变性，cosetTerm 直接从真正商集合 Quotient.lift 得出与代表选择无关的项，transfer_formula 对任意实际陪集代表函数验证总和正是原式 (17.1)。
- cosetTerm_translate 验证左乘置换陪集上的变换律；transferUnderlying_equivariant 通过真正有限集合置换重排求和得 G 等变性；transfer 得真正 G 表示态射、transferLinear 证明在同调上链中的线性。restrictLinear 是实际限制表示函子的态射映射，transfer_restrict 在每个实际态射处证明每项都是原值，和是 K.index 倍，而非同名抽象关系；transfer_precomp 对任意 G 线性预复合证明交换。
- 在任意实际 Rep 链复形 P 上，restrictCochains 与 transferCochains 是实际 linearYonedaObj（Hom 上链复形）间的真实上链映射，由实际边界态射的预复合相容性验证微分交换。transfer_restrict_cochains 是真正上链同态的等式；transfer_restrict_homology 利用实际 categorical homologyFunctor 的加性在任意度上得 (17.2)。
- restrictedResolution 复用 Mathlib 限制保投射与保同调，证明任意真实平凡 G 模的投射分解限制后仍是真实平凡 K 模的投射分解（包含原文自由分解）。groupRestriction、groupTransfer 用 Mathlib 真正 groupCohomologyIso 将同一分解上的实际态射传给真正 groupCohomology 对象，groupTransfer_restriction 严格证明全部 n 的 Hⁿ 上公式。
- transfer_natural、restrict_natural_homology 对任意真实链比较映射验证自然性。groupIso_precomp 利用 Mathlib 真正左导出计算同构的自然性及同调 opposite/unop 自然性，证明任意增广相容比较映射下，groupCohomologyIso 的相容性（非把待证自然性当假设）。restricted_comparison_commutes 核验比较映射限制到 K 后的真实增广交换；subgroupIso_precomp 将实际 canonical comparison 自然性传到 K。以投射分解的实际 lift identity 为比较， groupTransfer_independent 与 groupRestriction_independent 完整证明任何两真实分解选择所得真实 Hⁿ 映射完全一致。

Mathlib 已有 Shapiro、限制保投射/正合和通过投射分解计算实际群上同调 API，但未提供本命题一般有限指数有限左陪集转移。采用小类型以匹配当前 Mathlib 的真实 groupCohomology 宇宙；没有额外有限 G 或平凡系数作用限制。groupRestriction 精确采用原文同一分解的忘等变性定义，且已证明模型无关；没有另外证明与 Mathlib 另一现成 inhomogeneous-cochain map API 的等式，也不把它作为一个新对象。后续双陪集公式、Sylow 推论未计。没有改共享入口、已发布旧模块、教材或题解，索引声明只用标准公理。
