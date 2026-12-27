# 截断多项式块的实际 Ext/Tor 有限直和计算

来源：《同调代数》第 20 章 [练习 20.4](../../../books/homological-algebra/20_truncated_polynomial_module_blocks_and_positive_ext_tor.md) 与 [题解](../../../books/homological-algebra/SOLUTIONS.md#第二十章)，固定修订 dade604551f849fc529534e32d01d2fea8849d73。
- 题目第 80–84 行（ch20-ex04）；章 SHA256 992ebbbdbc7731bfc47aeed6a0bf9cce26e6f2dba754e6654ab03ff451a79c1a；区间 70e3c8f7d842e7f0ce311cef1f83a2bcee7f2e9a5d88f31d5aab860e0d6f3ef5。
- 题解第 653–665 行（ch20-ex04-answer，for ch20-ex04）；固定题解文件 SHA256 36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9；区间 05c04233db248e4a7ce147e79fa1c8e09b23b87edae475d1ad69775533855670。
- 两个完整块与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（a8eb2c963e9919fe82d1f8d7f753b37198a88932）及当前对应块字节相同。

[Lean 源码](TruncatedFiniteSumExtTor.lean) · [局部来源索引](TruncatedFiniteSumExtTor_SOURCE_INDEX.jsonl)

## 练习 20.4 及题解完整证明

- `derived_map_add` 直接取两个实际投射分解的映射提升，证明和也是和态射的真实提升，并复用 Mathlib 真 leftDerived_map_eq 与同调函子和复形映射加性，证明实际导出函子的加性。`derived_nattrans_add` 以同一真实投射分解及其真实自然变换计算式证明导出自然变换加性；旧 Ext/Tor' 的实际两变量加性逐一推导，包括 Ext 反变和线性 Yoneda 外层加性。
- `contravariantBiproduct` 明确把真实原双积包含/投影反转成实际目标投影/包含，验证两逆关系（包括实际双积总和）而得到同构；`extFiniteSum` 与 `torFiniteSum` 复用 Mathlib 加性函子保有限双积，构造任意有限族实际二变量逐对求值的嵌套双积同构。该证明直接用投射分解的真实态射和同调来建立加性，避免再次构建整条有限分解的直和。
- `extBlockFiniteSum`、`torBlockFiniteSum` 对实际截断环的真实正次导出群，复用 [TruncatedPolynomialPeriodic](TruncatedPolynomialPeriodic.lean) 已验收的每块 Ext/Tor 真实线性同构为 M_ell，不只比较维数。
- 真正标量限制沿 k→R，`blockRestrictionIso` 核对真实块限制标量后的同构（实际载体恒等），使用前一 [TruncatedSyzygyPeriod](TruncatedSyzygyPeriod.lean)（WorkResult 树 edea69a93f0b4a03ddd4370b04e26bbb6b66e5d8）的块代数等价和真实 k-finrank 结果；Mathlib 标准多项式商基给实际有限维性。真标量限制保双积、ModuleCat 双积与实际有限积同构，以及真实有限模维数和公式，构成真正 k 维数求和工具。
- `sourceFamily` 精确使用 M₂、M₅ 及字面自由正则模 R，`fullBlockIso` 给实际 R≅M₆；`targetFamily` 使用 M₁、M₄。`ext_example_matrix_dim`、`tor_example_matrix_dim` 对六对真实导出群证明正次数实际 k 维数分别为矩阵 (1,2;1,1;0,0)，每项等于 min(a,b,6-a,6-b)。
- `exampleExtIso` 与 `exampleTorIso` 为真正 V,W 上的实际导出群到真实矩阵块双积的同构；`exampleMatrixBlocks_dim` 通过两次实际有限双积的 k 维数相加得 5，从而 `exercise_ext_three_dim` 与 `exercise_tor_two_dim` 核证题设真实 Ext³ 和 Tor₂ 均为 5。

仅计此一项练习与配对题解；不重复计 20.2、20.3、20.5。47 个实际声明通过 pinned Lean、来源及允许标准公理 replay。未改旧模块、共享入口、教材或题解。
