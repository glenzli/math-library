# 同维不同乘法的真实自 Ext 代数（练习21.1）

来源：《同调代数》第21章 [练习21.1](../../../books/homological-algebra/21_yoneda_products_for_truncated_polynomial_modules.md)，固定修订 `7c248ea38076f0f296274cb4c663b40dae9057cc`，49–53行，`ch21-ex01`，区间 SHA256 `e3049b05d7f05c771405d53ccc8b738f1e7f21f5634f88529e0dce5fee3760a9`，整章 SHA256 `a8007e5cc10831173e3ffd4d36d166d926c4960a819780d289e29e70b74e5565`。

配对 [练习21.1解答](../../../books/homological-algebra/SOLUTIONS.md#第二十一章)，同固定修订，677–681行，`ch21-ex01-answer`，区间 SHA256 `97167943354196179b01690cffbc3420735a8a6809a42041e966454b523ec873`，固定版本整册答案 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。两唯一 ID 块与严格数学审校 `laplace-audit-s4-homological-ch13-24-20261227` 冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 的相应内容、当前工作树相应块逐字一致。整册答案同时有其他独立修改，不将工作树整册 SHA 相等作为前提，也没有修改任何教材。

[Lean 源码](YonedaEqualDimensionNonisomorphic.lean) · [局部来源索引](YonedaEqualDimensionNonisomorphic_SOURCE_INDEX.jsonl)

## 真实数学对象与完整正规形

- 复用 [TruncatedYonedaProducts](TruncatedYonedaProducts.lean)（SHA256 `d3d9a52d60cdaf9af6fa9ef52802c1f0345085268c22f70fc2c9140d3923f14f`）及 [TruncatedYonedaBases](TruncatedYonedaBases.lean)（SHA256 `b8d0943175886e85a5fb2e166218c210c3c2d912662bc0fae207f109c5c444c1`，冻结树 `4e95839f6447ded50cd96b1755fa30738a6794ad`）已经核证的真短正合扩张类、实际 Abelian.Ext 乘法和实际每次幂次基。 `V` 就是这些实际 Ext 的底层 k 模，`product` 完全使用 Mathlib 真实 Ext.comp，无另造乘法表替代原对象。
- `degree_cases` 覆盖零、每个正奇、正偶次数；`basisEveryDegree`、`dimEveryDegree`、`dimension_pair` 证明两例所有次数真实 k 维数均为1。`x_zero` 验证长度1时零次类的 x 在两例皆为零。 `mTwo_square` 证明第一例实际 η²=ζ≠0，`mThree_square` 证明第二例 η²=0，`mThree_eta_zeta_comm` 证明真实交换。
- 第一例：`etaPower` 从真实零次单位开始，递归使用真实 Ext.comp 构造每一 η^n。`etaPower_comp` 严格证明实际乘法的幂次相加，而不是由形式指数定义乘法；`etaPower_odd`、`etaPower_even` 核证实际 η 幂与前置真 ζ 迭代幂次基一致。`etaPowerBasis`、`etaPower_ne_zero` 证明每次唯一基为相应非零实际 η^n。
- 第二例：`mThreeZeroBasis`、`mThreeOddBasis`、`mThreeEvenBasis` 分别给出真实单位、真实 ζ^jη 和 ζ^{j+1} 基，均非零。`mThreeGenerator` 是以实际单位和实际 η 为初值，按真实乘 ζ 的两度递归建立的每次生成元；`mThreeGenerator_odd/even` 核证它们正是所述奇、偶真实基。`mThree_eta_mul` 通过真实结合律和 ηζ=ζη 核证 η 左乘各次数；`mThreeGenerator_mul` 对所有 i,j 和任意和次数精确证明实际两基元素乘积：双奇时零，否则恰为和次数的基元素。`mThreeGenerator_basis` 核证每次恰是一个真正基。
- `product_coefficients` 从 Mathlib 真 Ext 的 R 线性乘法和真实 k 限制标量证明任意 k 系数的乘积；`uniqueCoordinate`、`first_coordinates`、`second_coordinates` 证明所有齐次元素有唯一系数，不仅给出生成元的关系。`first_productCoordinates`、`second_productCoordinates` 给出**所有齐次元素**的乘法：第一例系数相乘、次数相加（普通一次生成元多项式代数 $k[\eta]$ 的齐次正规形）；第二例双奇时零，其余同上（$k[\eta,\zeta]/(\eta^2)$ 的齐次正规形，次数1和2）。此为完整分次正规形描述，无遗漏或额外关系。进一步 `coefficientIso` 从真正唯一坐标构造每个次数的显式线性等价；`firstGradedIso`、`secondGradedIso` 给出两个齐次正规形模型到真实 Ext 的逐次线性等价族，`firstGradedIso_product`、`secondGradedIso_product` 精确核证它们对任意次数和任意系数保存各自正规形的乘法。这是实际保次线性等价及完整乘法相容性，而非仅乘法表或存在性。

## 两个代数不保次数同构

`mTwo_degreeOne_scalar`、`mTwo_nonzero_square` 直接核证第一例任意非零一次类的真实平方非零，`mThree_all_square_zero` 证明第二例任意一次类的真实平方为零，而非仅基元。 `noGradeProductEquivalence` 量化每次真实 k 线性同构，并要求保存真正 Ext.comp；从次数(1,1)的乘法严格推出矛盾。因此不仅同维数而且真实保次数代数不可能同构，任意域特征均适用。

验证范围是练习要求的完整齐次坐标、真实乘法及真实非同构障碍，不另宣称已建立全局 DirectSum/MvPolynomial 的标准商环对象或其 Lean RingEquiv。该正规形的所有齐次分量、唯一系数和全部乘法明确核证，即练习中两个代数描述的等价完整数学数据。不是为正文通用定理21.2的整体分次商对象补齐全部未完成义务。
