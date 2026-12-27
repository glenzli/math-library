# Grothendieck 谱序列无高阶导出条件的完整反例

来源：《同调代数》第30章 [30.3 无高阶导出的条件不能省略](../../../books/homological-algebra/30_cartan_eilenberg_resolutions_and_composite_derived_functors.md)，固定修订 `b43f8c35f2ac5bf5c8408f6e413bbdd5f982e09d`，39–41行 SHA256 `4f546dd8773b64a0c4e096a9fb0dbdf042270328b6c36fe60a48ab058056bfac`，整章 SHA256 `38a558fcbdcf74043d44feee26cfc4ad2c73a87e6ff1251749e98a0b05f2b248`；该完整小节与历史严格审校 `laplace-audit-s4-homological-ch25-36-20261227` 树 `073b282e641563457cc9cb02eb5a400fa84bf726` 及当前源逐字一致。

[Lean 源码](GrothendieckAcyclicityCounterexample.lean) · [局部来源索引](GrothendieckAcyclicityCounterexample_SOURCE_INDEX.jsonl)

## 完整实际反例

- `F` 是真正 Mathlib linearCoyoneda 的 Hom(Z/m,-) 函子，`T` 是实际 m 湮灭子模（不是替代计算符号），`homTorsionEquiv` 在真实 Hom 生成元1求值；`homTorsionIso` 核证所有系数自然性。 `homLeftExact` 实际由代表函子保极限/遗忘反映极限得到，`torsionIdempotent`、`FIdempotent` 为真实自然同构 F∘F≅F。
- 一般整数模 B 的实际计算：`injective_mul_surj` 使用自由关系短正合列中 m 乘法的单态与注入延拓，证明非零 m 在任意注入整数模上满射。 `torsionInclusion`、`torsionSequence`、`torsionSequence_shortExact` 构造任意实际注入分解 J 上真正逐项短正合的上链复形列 0→T(J)→J→J→0；真实长正合上同调用于 `rightDerivedTCokernel` 与 `rightDerivedTHigher`，证明任意 B 的真 R¹T(B) 为实际乘 m 余核、高阶全部消失。 `derivedIso` 用 Mathlib 真诱导 rightDerived 自然映射，`rightDerivedFCokernel`、`rightDerivedFHigher` 转为真正 R^iF，`mul_range_mem_iff` 逐元素核证商的关系恰 mB，`rightDerivedFZero` 直接复用标准左正合 R⁰F 自然同构。该计算是同一右导出值的注入分解证明，无需重复建造前文自由分解。
- 复用已验收实际 [CyclicInjectiveResolution](CyclicInjectiveResolution.lean)（SHA256 d640766efd3eedfa1f24a466da0b300bfdd88013731f2b2460f8185121133216）、[CyclicModules](CyclicModules.lean)（SHA256 d34baf1711deb5471c56b60011672febd11339b9549bfbafc68fd30f69f2ad6a）、[IntegerResolutions](IntegerResolutions.lean)（SHA256 5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898）。I=Q/Z 真注入，`injectiveTEquiv` 用真实核像正合证明 T(I)≅Z/m；对 A=Z/m 实际有理注入分解经函子得到零微分，`rightDerivedFLow` 给真 R⁰F(A)、R¹F(A)≅A。 `notAcyclicIso`、`injective_fails_acyclic` 证明 I 注入但真 R¹F(F(I))≠0。
- `E2` 是实际迭代右导出对象 R^pF(R^qF(A))；`E2Low`、`E2Outside` 核对全部四格为 A，其余零。 `E2_top_right_nonzero` 真非零，`no_spectral_differential_from/to_top_right` 是 r≥2 不能有入/出非零箭头的精确度数排除。 `composite_R2_zero` 直接对实际 F⋙F 的 R² 验证零，`composite_higher_zero` 对所有系数证高阶零。 `impossible_subquotient` 更强地证明任何真实由单态/满态构造的总二次对象的子商都不可能是非零 E₂(1,1)，故按原文删去无高阶导出假设得到的收敛结论矛盾。
- 仅证该完整反例（及其中一般系数导出公式），不声称构造一般 Grothendieck 谱序列或其收敛定理。整数模用最小 universe，足以覆盖反例。57个声明通过实际 pinned Lean 及精确公理重放。
