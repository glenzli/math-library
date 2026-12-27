# 循环群扩张的提升幂与二阶上同调范数商

来源：《同调代数》第 16 章 [第 16.3 节](../../../books/homological-algebra/16_group_extensions_and_second_cohomology.md)，命题 16.3（用幂读循环群的二阶类），固定修订 787e425dfbff8f1ec8e796665ee5b2b81804d057 的 50–63 行。章 SHA256 05726b27ac57a4c581eaf8fc9773739afc3759f6e06685ecba27f88317212747，与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）及工作树字节一致。无稳定 h-* 锚，按固定修订的精确字节区间索引。

[Lean 源码](CyclicExtensionPowers.lean) · [局部来源索引](CyclicExtensionPowers_SOURCE_INDEX.jsonl)

## 命题 16.3：完整证明

- 选标准循环群 C_n=Multiplicative(ZMod n)，n>0；代表指数为 ZMod.val，逐一证明所有元素由生成元得到、生成元 n 次幂为一、代表模 n 相加。任意小交换系数群 N 的乘法对应教材 M 的加法，实际给定作用不必平凡。invariants 由全群不变性组成实际子群，generator_fixed_iff 证明仅检验生成元等价；normHom 是从 N 到不变子群的实际群同态，值是真范数乘积（原文之和），利用循环轮换逐项证明不变。
- lift_power_exists、lift_power_invariant 对任意实际 GroupExtension 中任一生成元提升 T 证明 Tⁿ=i(a)，且 a 真正不变。shifted_lift_pow 给出对任意自然幂 j 的 (i(b)T)^j=i(∏_{i<j} t^i b) T^j；changed_lift_invariant 特化为 n 次幂及真实 Norm，lift_difference 证明任意两提升唯一差一个核元素。
- powerSection 用指数 0≤j<n 作真正截面，powerSection_factor 由群幂与欧几里得除法精确证明其因子集为 c_a(t^j,t^l)=a^{floor((j+l)/n)}；carryCocycle 直接证明总进位的结合一致、闭链条件及规范单位值。carryLift_pow 构造所有 a 的真正扭群中的提升及逐幂公式，carryLift_power_n 证其 n 次幂精确为 i(a)，包括 n=1 时应取的提升 i(a) 而非必为单位。
- 复用刚验收的 [GroupExtensionH2](GroupExtensionH2.lean) 实际群扩张与实际 H² 分类（WorkResult math1228-homological-group-extension-lean-verified，树 3c12cba5782b11d83f9918479215bc04f391d4f7），未改它。carryHom 是从不变系数到 Mathlib 实际 H² 的群同态，乘法相容性直接来自 c_(ab)=c_a c_b 和真正 H2π；carryHom_surjective 由真实扩张、提升及其不变量逐个得到。
- norm_range_eq_carry_ker 双向严格证明其核恰为真实范数像：若不变量为范数，则实际提升可修正到 n 次幂一，由 splitting_of_lift_power_one 造真正群同态截面，故真实 H² 类为零；反向若类零则实际扩张分裂，其同态提升 n 次幂一，由提升差公式得到 a 为范数。normQuotientEquiv 是 M^G/NM 到实际 H² 的群同构（取逆即原文方向），normQuotientEquiv_apply 证其值恰为进位因子而非任意抽象同构。
- extension_class_in_norm_quotient 证明任意实际扩张之 H² 类由其实际提升幂的残余类读出；equivalent_iff_power_diff_norm 直接证明两真实扩张保持两端等价当且仅当其不变量的差在范数像中；residual_class_independent 证明提升选择不改变真正商群类。

Mathlib 已有有限循环群周期分解的 H² 计算，但上述明确提升幂/实际扩张/进位闭链/实际 H² 比较不是复写该结果。除 Mathlib 作用到表示的通常小类型范围，未加入额外假设。后续例 16.4 与练习未计为已形式化。未改任何旧模块、共享入口、教材或题解，所有列入索引的声明只用标准公理。
