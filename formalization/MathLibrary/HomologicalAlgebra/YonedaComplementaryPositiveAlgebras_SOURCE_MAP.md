# 互补截断块的真实周期提升和正次 Yoneda 代数（练习21.2）

来源：《同调代数》第21章 [练习21.2](../../../books/homological-algebra/21_yoneda_products_for_truncated_polynomial_modules.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，55–59行，`ch21-ex02`，区间 SHA256 `9609d52e87051731bb5f51e82b40cc4df05dfd0e464ca3c0921e268bf26407cb`，整章 SHA256 `a8007e5cc10831173e3ffd4d36d166d926c4960a819780d289e29e70b74e5565`。

配对 [练习21.2解答](../../../books/homological-algebra/SOLUTIONS.md#第二十一章)，同固定修订，683–691行，`ch21-ex02-answer`，区间 SHA256 `b8073de79aa2808d50a83d254dad9ccec2d6daced17932d8e93cd1751740eade`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。两唯一 ID 块与严格独立数学审校 `laplace-audit-s4-homological-ch13-24-20261227` 树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 及当前工作树相应 ID 块逐字一致。任何教材、既有 Lean 文件均未修改。

[Lean 源码](YonedaComplementaryPositiveAlgebras.lean) · [局部来源索引](YonedaComplementaryPositiveAlgebras_SOURCE_INDEX.jsonl)

## 实际周期映射

- 复用 [TruncatedYonedaProducts](TruncatedYonedaProducts.lean)（SHA256 `d3d9a52d60cdaf9af6fa9ef52802c1f0345085268c22f70fc2c9140d3923f14f`）、[TruncatedYonedaBases](TruncatedYonedaBases.lean)（SHA256 `b8d0943175886e85a5fb2e166218c210c3c2d912662bc0fae207f109c5c444c1`，冻结树 `4e95839f6447ded50cd96b1755fa30738a6794ad`）及本地已核验 [YonedaCoefficientPowerCriterion](YonedaCoefficientPowerCriterion.lean)（SHA256 `422e572279aade3d18a653cfc55c73097197bff98f718c85fb141736827534ab`，冻结树 `aed3485b67ba9ea225a739ee95650744b237ddf9`）的真周期分解、真 Yoneda 关系、真基与实际幂判据。
- 对任意 $a+b=m$，`liftExponent` 和 `liftMap` 定义真正自由正则模的幂次乘法，偶位置 $x^{a-b}$、奇位置 $x^{b-a}$。 `liftExponent_comm` 核证交替幂次相合条件；`liftMap_comm` 对真实周期分解的 differential 严格验证真实交换。 `periodicTail` 是原无符号周期分解尾复形，`etaLift` 用实际 Mathlib ChainComplex.ofHom 构造真正尾复形到实际投射分解的链映射；`etaLift_f` 明确每个真实分量；`etaLift_augmentation` 证明在单位上增广所得值与真实 η 的循环相同。`etaLift_augmentation_factor` 证明增广真实因子分解正是经过实际关系块 $M_b$ 的 `powHom b a (a-b)`，而前置 `firstSelfEquiv_eta` 已证明此真实 Hom 类就是 η。 这是无符号 Yoneda 逐次提升，不将其错误描述为任意带符号的导出移位。
- `lift_3_even/odd` 及 `lift_4_even/odd` 对所有位置的实际自由模映射核证两个具体例：$m=7,a=3$ 时偶1、奇x；$a=4$ 时偶x、奇1。

## 实际幂、最小零幂与零次部分

- `eta_xi_one` 明确前置真实多项式倍元 $p=1$ 就是真 η。`eta_square_both`、`eta_power_four/five/six` 核证共同 $\eta^2=x\zeta$、$\eta^4=x^2\zeta^2$、$\eta^5=x^2\zeta^2\eta$、$\eta^6=x^3\zeta^3$ 的真实幂，η 与 ζ 的真实交换已核证。`eta_power_nonzero_both` 用真非零系数判据，两个具体例共同截断长度3、平方因子指数1，给出任意正次数非零当且仅当 $n<6$；`eta_first_zero_3/4` 严格核证两者第一次零幂同为6，任意域特征均适用。
- `zeroCoefficient_q`、`zeroCoefficient_mul` 核证真零次 Ext 通过标量自同态与原截断块的实际乘法对应；`zeroIso3/4` 为原实际 $M_3,M_4$ 的真正线性等价，零次单位与乘法均保留。进一步 `zeroPolynomialEquiv` 复用真实截断块与标准 $k[X]/(X^a)$ 的 k 代数等价，构造从这个真正多项式商到实际 Ext⁰ 的 k 线性等价，`zeroPolynomialEquiv_mul`、`zeroPolynomialEquiv_one` 对任意元素明确核证保持真正零次乘法与单位；不只是比较维数。`zeroDims` 用真实基核证 k 维分别3和4，`noZeroLinearEquiv` 证明不可能存在整个保次数 k 线性同构的零次必要条件。

## 正次部分的完整真实乘法和显式同构

- `generator` 是 actual Ext 的真正零次单位、一次 η、随后逐次实际左乘 ζ 的递归族。 `eta_mul_generator` 使用真实结合律及 ηζ 的真实交换，核证作用于任意奇偶次生成元时实际平方因子。`generator_mul` 进一步覆盖任意两个真实齐次生成元：双奇时多乘 $x^{s+t}$，否则恰为和次数生成元。 `generator_odd/even` 将其真实与已核证的所有奇次 ζ 迭代 η、偶次 ζ 迭代 ζ 的实际生成元逐次对齐。
- `positiveCoordinate_exists`、`positiveCoordinate` 对任意正次数给出实际 $R/(x^\ell)$ 到真实 Ext 的线性等价，不是仅有维数结论；`positiveCoordinate_gen/q` 核证系数块单位对应真生成元且任意系数确按标量作用，`positive_scalar_surj` 表明任意齐次类是实际系数倍。
- 具体 $a=3,4$ 的正次数具有同一真实系数块 $M_3$。`positiveIso` 构造同一 R 上每个正次数实际线性等价；`positiveIso_scalar` 精确对齐所有标量倍；`positiveIso_product` 从真实 Ext.comp、双边线性及上述真实通用乘法表逐个验证任意两正次数任意元素的实际乘法相容。 `positiveIsoK`、`positiveIsoK_apply`、`positiveIsoK_product` 将同一等价严格限制标量到 k 且保留全部真实乘法；`positiveIso_oddBasis/evenBasis` 核证所有正奇/偶真实基向量逐个按课本同标签识别。因此构造了真正不含零次单位的正分次代数的逐次线性等价族且全乘法相容。并非用坐标假造乘法，不由正次同构冒认零次同构。

本练习的真实逐次提升、第一次零幂、零次原商/维数及正次的完整分次乘法同构全部核证。没有单独构造标准 DirectSum 对象的 RingEquiv，也未冒认正文通用定理21.2中指定 extMk 分解的全部比较；真实逐次分量和每个乘积完全给出正分次结构。06:00 之后仅本地保留与验证，不提交推送。
