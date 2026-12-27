# 循环群二阶上同调的实际拉回：练习 16.5

来源：《同调代数》第 16 章 [练习 16.5](../../../books/homological-algebra/16_group_extensions_and_second_cohomology.md)（95–99 行，ch16-ex05）及 [精确题解](../../../books/homological-algebra/SOLUTIONS.md)（508–520 行，ch16-ex05-answer）。固定修订 c054a935b1d31b3c45e97503351592a1e770677e。章 SHA256 05726b27ac57a4c581eaf8fc9773739afc3759f6e06685ecba27f88317212747；答案块 SHA256 eb09990b78b3e4f90f4db2f31692406889684b9b1ee7045d9d4848d7737674d8。两者与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）和当前对应工作树字节一致。共享 SOLUTIONS.md 整文件采用固定修订哈希，当前对应答案块精确比较，未编辑共享题解。

[Lean 源码](CyclicExtensionPullback.lean) · [局部来源索引](CyclicExtensionPullback_SOURCE_INDEX.jsonl)

## 题干及答案的完整形式化

- 对任意 n,q≥1，使用标准 C_n=Multiplicative(ZMod n)，系数为任意小交换群 N（乘法记号等价原文加法群 M），明确规定平凡作用。不限制整数 j 非负；cyclicMap 由整数乘 j 经 ZMod.lift 产生真实群同态，cyclicMap_generator 证明 u 被送到 t^j。
- pullbackGroup 是 G×E 中真实满足 π(e)=f(g) 的对子子群，pullbackExtension 构造真正 Mathlib GroupExtension（核单射、商满射、像等于核），pullback_fixed 证明固定平凡作用；pullbackSection 给实际拉回截面，pullback_factor 证明实际因子为原因子沿同态预复合。
- actualMap 是 Mathlib 本身的 groupCohomology.map（系数映射为平凡表示间的单位）。actualMap_class 用 Mathlib H2π_comp_map_apply 核验实际 H² 映射确实由因子预复合诱导；pullback_class_naturality 将真实扩张的拉回与实际 H² 映射比较。
- pullbackLift 对实际原扩张的任意提升 T 构造真拉回群中的提升 (u,T^j)；pullbackLift_power 从 n|qj 与 T^n=i(a) 推导真正群等式 (u,T^j)^q=(1,i(a^{qj/n}))。指数运算用整数幂，覆盖负 j、平凡循环群等边界。
- 复用已独立验收的 [GroupExtensionH2](GroupExtensionH2.lean)（WorkResult 树 3c12cba5782b11d83f9918479215bc04f391d4f7）及 [CyclicExtensionPowers](CyclicExtensionPowers.lean)（WorkResult 树 753ce90b982a344f1fbf2cce51189be8258a88b1）。trivialNorm 证明范数是 n 次幂，trivialCarry_ker 证明 carry 类映射核恰 n 次幂像，trivialQuotientEquiv 得真实 M/nM 与实际 H² 的同构。cohomology_pullback_formula 由实际拉回提升幂和实际 H² 自然性计算真实 cohomology.map，而非从欲证的商映射定义 H² map。quotientPullback 是该真实映射经上述同构共轭的实际商群同态，quotientPullback_formula 与教材公式完全一致。
- representative_change_power 证明将 a+n b 的代表改动后所得值比原值多 qj b（乘法记号为 (b^j)^q）；representative_change_quotient 证明商中相等。cyclicMap_shift 证明 j↦j+n 的实际群同态相同，pullbackExponent_shift 证明 qj/n 的增量为 q，exponent_change_quotient 证明后者仅改变一个 q 次幂，故同态指数代表选择无关。

此为一个独立完整练习及相应题解，不重复统计已验收引理 16.1、定理 16.2、命题 16.3。只使用 Mathlib 真 H² functoriality API 及前批真实数学证据；未改任何旧文件、共享入口、教材或题解。所有索引声明仅使用标准公理。
