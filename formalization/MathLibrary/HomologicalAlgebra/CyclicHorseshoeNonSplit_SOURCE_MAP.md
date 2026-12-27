# 非分裂循环扩张的真实注入马蹄分解

来源：《同调代数》第30章 [练习30.1](../../../books/homological-algebra/30_cartan_eilenberg_resolutions_and_composite_derived_functors.md) 与 [配对题解](../../../books/homological-algebra/SOLUTIONS.md#第三十章)，固定修订 `7f13028ca0d2122219a7e506a1559d67b3355fa4`。题目47–51行，`ch30-ex01`，SHA256 `37ded4ef44e8ba35e6cdb70a788f406547e85349b768f04851b11124c878ece0`；题解1047–1051行，`ch30-ex01-answer`，SHA256 `ebc9d74d3cde51914cbbf377635992acc41c561fae37e7accd527407c9d45a54`。整文件哈希见局部索引。两完整块都与历史严格审校 `laplace-audit-s4-homological-ch25-36-20261227` 树 `073b282e641563457cc9cb02eb5a400fa84bf726` 及当前对应块完全一致。

[Lean 源码](CyclicHorseshoeNonSplit.lean) · [局部来源索引](CyclicHorseshoeNonSplit_SOURCE_INDEX.jsonl)

## 完成本练习与配对题解

- `inclusion`、`reduction` 是真实 Z/2 → Z/4 → Z/2 模箭头；逐代表核证乘2和约化，`coefficientSequence_shortExact` 为真实正合列。 `no_coefficient_section` 证明没有实际模截面，因为奇数模四类不被2杀掉。
- 两端 `endResolution` 复用已发布真实有理注入分解（[CyclicInjectiveResolution](CyclicInjectiveResolution.lean)，SHA256 d640766efd3eedfa1f24a466da0b300bfdd88013731f2b2460f8185121133216）。 `pair_injective` 用真实注入性逐坐标延拓，证明 (Q/Z)^2 真注入。两项中间分解的微分 `pairD` 为 (x,y)↦(2x−y,2y)，`midInc_intCast` 证明实际系数嵌入为 (a/4,a/2)；`middleSequence_shortExact` 核证实际嵌入单射、核像正合、微分满射。 `midResolution` 构造实际 Mathlib InjectiveResolution（真实上链复形、注入对象、增广准同构）。
- `complexIn`、`complexOut` 是真实链包含/投影，与增广和原系数箭头可交换；`degreeSplitting` 在所有度提供实际直和分裂，`horseshoe_shortExact` 核证实际分解复形短正合。
- `augmentationH0` 是任意真实注入分解的 H⁰ 比较，`augmentationH0_natural` 核证相容提升的真实自然性。 `no_chain_section_any_resolutions` 证明任何所选相容注入分解的链截面都会诱导原系数截面，矛盾；`horseshoe_not_split` 对具体真马蹄实例证明不可能整体分裂。
- 只计本完整练习及配对答案的具体马蹄与任意相容分解不分裂结论；不声称独立证明一般马蹄引理或 Cartan–Eilenberg 分解全构造。50个声明实际 pinned Lean 与精确公理重放核验。
