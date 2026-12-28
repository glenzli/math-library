# Concrete cyclic derived tensor/Hom comparison

- Exact source: [books/homological-algebra/11_derived_tensor_and_derived_hom.md:159–163](../../../books/homological-algebra/11_derived_tensor_and_derived_hom.md#L159-L163), SHA256 `bcef281e32c977dfcd9238849c9db94a01cace4147a60a009310a3505b68355d`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:308–312](../../../books/homological-algebra/SOLUTIONS.md#L308-L312), SHA256 `049bd8f3fc26bd30546edcffcf9c2379d2a36ff36fd6ae5832d501935b1e9ddd`.
- Fixed Git revision: `ae1ed6b9d164ac8515ac04a57b179ba1ac295831`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; complete marked blocks and specifically relevant context byte-identical.
- Context SHA256: 75–83 `23844f013a7f85cf3acdac9a2181890950f8d1b1bf5d3f84cbc1f95ce70886fa`, 96–103 `674a638ba4535739f66cdfdff6429620d2ae49e6cd43a324eafd692731313d92`.
- Published direct/transitive project dependencies, verified byte-identical in fixed revision, current revision and working tree: IntegerResolutions `5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898`, CyclicModules `d34baf1711deb5471c56b60011672febd11339b9549bfbafc68fd30f69f2ad6a`, CyclicExtConnecting `2448d1adae44483093310373b9f629a5240ef40e641aa803ed48201fcf793fba`.

## Mathematical scope

原题159–163、题解308–312及相关上下文75–83、96–103在固定 HEAD、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前工作树逐字一致。固定非零自然数 p，此含原文素数 p，S 为实际模范畴整数模 ZMod p。resolution 复用已有实际整数循环短正合列及 twoTermProjectiveResolution；P 是其实际 cochainComplex，P_KProjective 和 P_quasiIso 证明相应 K-投射性及实际增广拟同构，Pzero/Pneg/Poutside 精确得自由两项及外次零对象，Pd 证明实际微分为乘 p。tensorModel 是真实 ModuleCat 张量函子作用于 P；tensorMultiplicationZero 对真实张量纯张量扩张验证模 p 后乘 p 微分为零；tensorDifferentialZero 和 tensorSplit 核验全次数的复形微分及实际双积分解。tensorDerivedSplit 将此复形分解用真实 DerivedCategory.Q、双积保持及单项移位同构变成导出范畴中的 S[1]⊞S。dualModel 是 Mathlib 真实 HomComplex 的整数模值共链复形，每次为 Cochain P Z[0] n、微分为 δ_hom，真实 δ²=0；dualCoordinate、dualOutside、dual_d_formula 分别证明在0、1次取值的整数坐标、其余次数实际零对象、真实微分为乘 -p。dualSplit 由逐项同构及微分交换核验真实链同构到 P[-1]。dualDerivedIso 通过实际拟同构、Q 与移位交换给双重 Hom 模型在导出范畴中同构到 S[-1]，dualShiftIso 进一步使 [2] 转化为 S[1]。leftHomCoordinate 对实际 DerivedCategory 的 Hom(tensorD,Z[2]) 使用真正双积态射坐标、实际移位自等价、Mathlib 的 Abelian.Ext.homAddEquiv 和已发布 Ext¹(S,ℤ)≃ZMod p、Ext²(S,ℤ) 真正零群；rightHomCoordinate 对实际 Hom(S,dualD[2]) 复用对应 Ext¹(S,S)≃ZMod(gcd p p) 及 gcd=p。concreteAdjunctionComparison 将两个确切实际 Hom 群通过已证明的共同加性坐标同构起来。完整匹配原题解中两个具体模型、两个 Hom 值及比较；所计算的 derived functor 模型使用实际有界自由/K-投射替代，而非把结果当假设。这里没有构造 Mathlib 全局导出张量/内部 Hom 函子或证明定理11.4的一般自然伴随，亦未将最后的具体群坐标比较认证为一般伴随的单位/余单位所诱导的规范映射；不计其中任何一般定理。

## Verification

All 51 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
