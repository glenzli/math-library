# 截断块的真实 Yoneda 各次数基与具体例（定理21.2 补证，仍 partial）

来源：《同调代数》第21章 [定理21.2](../../../books/homological-algebra/21_yoneda_products_for_truncated_polynomial_modules.md)，固定修订 `c44d4cf14439e1a5e4238ec323ded5b42c226ca7`，20–43行，SHA256 `0c02ad8383bf229ec47a34faa66dc88ffa8b8a256fa183c522ede8bb02baee69`，整章 SHA256 `a8007e5cc10831173e3ffd4d36d166d926c4960a819780d289e29e70b74e5565`。与严格数学审校 `laplace-audit-s4-homological-ch13-24-20261227` 树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 及当前源码逐字一致。

[Lean 源码](TruncatedYonedaBases.lean) · [局部来源索引](TruncatedYonedaBases_SOURCE_INDEX.jsonl)

这是 [TruncatedYonedaProducts](TruncatedYonedaProducts.lean) 同一定理的增量补证，而不是另一项课本定理。该模块（SHA256 `d3d9a52d60cdaf9af6fa9ef52802c1f0345085268c22f70fc2c9140d3923f14f`）提供真实短正合列、实际 Abelian.Ext 类、实际乘法关系、零次中心作用、幂次湮灭及乘 ζ 的维移同构。本模块复用 [TruncatedPowerRepresentatives](TruncatedPowerRepresentatives.lean)（SHA256 `9fcdcf14f197ba51794d8f041df76fbae48e0d9af714fdf77cc0ed64d22a8cb4`）已真实核证的有限截断块幂次基及限制标量接口。

## 实质已证明部分

- `firstMap` 是真实 Ext 长正合列连接映射，由短正合列的扩张类与零次 Hom 真拼接给出；`firstMap_surjective`、`firstMap_kernel_iff` 直接由 Mathlib 反变 Ext 长正合列以及正则自由模投射性得证。目标自身截断块上限制映射为零（`restrict_to_self_zero`），故 `firstSelfEquiv` 是实际 Hom 到 Ext¹ 的线性同构，而非事先假定维数。实际 `eta` 对应循环代表 $x^s$（`firstSelfAnn_eta`）。`oddCoefficient` 由标量乘 η 的真映射下降至 $R/(x^\ell)$；注入、满射分别核证，得到真正 `oddEquiv`。
- `evenFactor` 通过一次真实连接映射及真实维移组成；单位自同态的像正是实际两次扩张拼接 ζ，核心的限制映射判据保留真正长正合信息。`evenCoefficient` 是 $R/(x^\ell)$ 的标量类映射到 Ext²，使用实际核判据及正则模映射代表证明双射，得到 `evenEquiv`。`endoEval`、`zeroEquiv` 证明零次 Ext 真实等同原截断块 $M_a$，其生成元对应实际恒等同态对应的 Ext₀ 类。
- `zetaShiftAt` 在每个任意正次数上采用实际 Ext 乘 ζ 的真实线性同构。`degree_formula` 核证递推次数为 $d+2j$；`zetaIterate` 每一步都使用实际 Ext.comp，而非坐标定义的乘法。`oddIterEquiv` 和 `evenIterEquiv` 运送上述系数块到真实 $2j+1$ 和 $2j+2$ 次 Ext 群，且生成元分别对应真实 ζ 的反复左乘 η、ζ 的反复左乘 ζ。
- `transportedPowerBasis` 将已核证的实际截断块幂次基，通过真实限制标量同构及线性同构运输到实际 Ext 群。 `zeroBasis_repr`、`oddBasis_repr`、`evenBasis_repr` 不仅给出基的存在和维数，而且逐个验证基向量确实为 $x^i$、$x^i\zeta^j\eta$、$x^i\zeta^{j+1}$，次数和系数范围均显式。奇次基结合上一模块已经核证的 η、ζ 真实交换关系理解为原文顺序。
- 具体任意域例 $m=5,a=2$：`Example.eta2_eq`、`eta2_nonzero`、`eta3_eq`、`eta3_nonzero`、`eta4_zero`、`eta4_iter_eq` 验证真实 η 平方为 $x\zeta\ne0$，立方为 $x\zeta\eta\ne0$，四次为零并且与逐次真实拼接一致；`Example.zeta_powers_nonzero` 验证所有正次 ζ 幂均非零。非零从真正基向量非零推出，无域特征限制。

## 未证明边界

本补证与原模块合起来已经核证实际 Yoneda 乘法关系与真实各次幂次基，因此分次代数描述的关键数学成分已齐备。但尚未构造原文整个分次多项式商到 Ext 直和的显式保次数代数同构，也未逐项将上述实际扩张拼接类与特定周期投射分解的 extMk 坐标比较。原文 $a=m$ 退化情况的全部结论不计在本次补证。故同一源定理状态仍为 partial，不重复计新对象，不将形式化覆盖夸大为完整。无新增习题。
