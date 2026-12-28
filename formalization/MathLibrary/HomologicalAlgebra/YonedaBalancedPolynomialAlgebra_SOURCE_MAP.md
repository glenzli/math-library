# 平衡截断块的真实分次多项式正规形与非零奇次平方（练习21.3）

来源：《同调代数》第21章 [练习21.3](../../../books/homological-algebra/21_yoneda_products_for_truncated_polynomial_modules.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，61–65行，`ch21-ex03`，区间 SHA256 `62d31300ce6e7f85fd1a57f0aeecace09ae985703002bf0b0c9d70e2b6a32a6a`，整章 SHA256 `a8007e5cc10831173e3ffd4d36d166d926c4960a819780d289e29e70b74e5565`。

配对 [练习21.3解答](../../../books/homological-algebra/SOLUTIONS.md#第二十一章)，同固定修订，693–697行，`ch21-ex03-answer`，区间 SHA256 `ec36d20269b349a47e4d8c5e2c31a06206bbe71a84b37d7ff85fc2665e2d5316`，固定整册答案 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。两唯一 ID 块与严格独立数学审校 `laplace-audit-s4-homological-ch13-24-20261227` 树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932`、当前工作树相应块逐字一致。任何教材与既有 Lean 源均未修改。

[Lean 源码](YonedaBalancedPolynomialAlgebra.lean) · [局部来源索引](YonedaBalancedPolynomialAlgebra_SOURCE_INDEX.jsonl)

## 练习的完整数学结论

- 任意域 k，真实环 $R=k[x]/(x^8)$，$a=b=4$。复用前置真实关系、真系数模及真实各次生成元，包括 [YonedaComplementaryPositiveAlgebras](YonedaComplementaryPositiveAlgebras.lean)（SHA256 `53e93c64ad642781519b4c9c07aa742282c4438ab6250b659d5ac8443941304f`，本地冻结树 `9734287e5a894f7e7b429b61f10bff6be741c76f`）与它依赖的 [YonedaCoefficientPowerCriterion](YonedaCoefficientPowerCriterion.lean)（SHA256 `422e572279aade3d18a653cfc55c73097197bff98f718c85fb141736827534ab`，本地冻结树 `aed3485b67ba9ea225a739ee95650744b237ddf9`）。
- `balanced_parameters` 核证此处截断长度 4、平方附加指数0。`eta_square` 真实证明 η²=ζ，`eta_square_nonzero` 证明其实际非零，直接使用真实真短正合扩张类及实际 Ext.comp，没有假设特征或除以2。`balanced_generator_mul` 从实际通用齐次乘法表证明本例所有次数的实际生成元乘积恰是和次数生成元，没有奇偶额外符号或 x 系数。`eta_power_generator` 核证真实 η 的所有次幂就是这些真实生成元（包括零度单位）。
- `coefficientEquiv` 将真实 $R/(x^4)$ 的每个次数实际 R 线性等价到实际 Ext 群（零次与所有正次）；`coefficientEquiv_gen/q` 核证实际单位送到真正 η 幂并保留任意系数作用。`coefficientEquiv_mul` 用真实 Ext.comp 双边线性及真实生成元乘积，核证任意次数 i,j、任意真实系数 z,w 的乘积正是原商环乘法。
- `gradedPolynomialIso` 复用真实 Block 与标准 $C_4=k[X]/(X^4)$ 的 k 代数等价，给出从这个真正多项式商到每次真实 Ext 的显式 k 线性等价；`gradedPolynomialIso_mul` 对任意 i,j 及任意标准多项式商系数证明实际乘法相容；`gradedPolynomialIso_unit/eta/one` 核证真正零度单位及一次 η、所有 η 幂。因此每次实际齐次元素均唯一为 $C_4$ 的系数乘 η^n，任意齐次乘积使用普通系数乘法与次数相加；这是 $C_4[\eta]=k[x,\eta]/(x^4)$ 的完整分次正规形。没有单独构造全局 DirectSum/MvPolynomial 商类型的 RingEquiv。
- `eta_power_nonzero` 用实际正规形等价及非零单位证明任意 η 幂都不为零；`all_dimensions` 核证所有次数真 k 维4；`x_four_annihilates` 证明 x⁴ 的实际标量作用湮灭所有真 Ext 类。因此简化后的共同截断关系为 x⁴=0，实际 η²=ζ 非零说明无奇次恒反交换的符号约定，任意域和特征2均适用。练习要求的简化模型、非零奇次平方、无特征限制全部核证。

## 答案附带的指定 P₂ 代表核证及明确余项

- `lift_identity` 和 `etaLift_identity` 核证前置真正无符号周期尾复形链映射的每个真实自由模分量都是恒等；`twoLift_augmentation` 验证两次指定提升复合再增广恰是 P₂ 的真实增广映射。`secondCocycle` 是实际 pinned ProjectiveResolution 的 P₂→M₄ 映射，`secondCocycle_value` 在单位上真实值为1，`secondCocycle_is_cycle` 验证真正循环条件；`second_boundaries_zero` 对任意 P₁→M₄ 真映射证明真正入边界为零，`secondCocycle_nonzero` 核证单位循环非零。
- `secondResolutionClass` 用真正 Mathlib ProjectiveResolution.extMk 构造上述 P₂ 单位循环的实际 Ext² 类，`secondResolutionClass_nonzero` 使用真 extMk_eq_zero_iff 严格证明无边界且该实际类非零。`secondCocycle_spans_maps`、`secondResolutionClass_spans` 证明每个真实 P₂ cochain 是该增广的后复合标量倍，故该真 extMk 类生成真实 Ext²。`secondResolutionClass_coordinate_unit` 进一步核证其在上述实际 ζ 系数坐标中为一个可逆元。
- **精确未证比较：** 虽已证明真实 η²=ζ≠0、实际两次身份提升确实读出 P₂ 单位循环、真实 extMk 单位循环非零并生成，且两者在真实系数坐标恰差一个单位，但尚未直接在 Mathlib 内核中证明使用真实短正合 extClass 拼接定义的 ζ 与这个特定 ProjectiveResolution.extMk 类的字面相等（该单位为1）。这个具体归一化比较保留为配对答案的 partial 边界。不将两种非零生成元偷换为同一个，也不冒认通用正文定理21.2全完成。练习主要求已独立完整核证。

06:00 后仅本地验证与保留，不提交或推送。
