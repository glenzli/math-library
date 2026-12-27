# 截断多项式块的实际 Ext/Tor 幂次代表与零次维数

来源：《同调代数》第 20 章 [练习 20.3](../../../books/homological-algebra/20_truncated_polynomial_module_blocks_and_positive_ext_tor.md) 与 [题解](../../../books/homological-algebra/SOLUTIONS.md#第二十章)，固定修订 dade604551f849fc529534e32d01d2fea8849d73。
- 题目 74–78 行（ch20-ex03）；整章 SHA256 992ebbbdbc7731bfc47aeed6a0bf9cce26e6f2dba754e6654ab03ff451a79c1a，区间 ac0e50f5ebdceecbd4fa8a5909eb6c45297e8d140be7474ce5054c6ef7dbae06。
- 题解 647–651 行（ch20-ex03-answer，for ch20-ex03），固定题解文件 SHA256 36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9，区间 cca11647dc7754487029bd709fcea7c9680c1f70720d01e309fc6cc3a16c7e81。
- 两个完整块逐字匹配历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（a8eb2c963e9919fe82d1f8d7f753b37198a88932）与当前对应块；其余题解内容未改。

[Lean 源码](TruncatedPowerRepresentatives.lean) · [局部来源索引](TruncatedPowerRepresentatives_SOURCE_INDEX.jsonl)

## 完整练习及配对题解

- `blockPolynomialEquiv_mk` 核对前一实际 k[X]/(X^a) 与真实循环块代数等价（[TruncatedSyzygyPeriod](TruncatedSyzygyPeriod.lean)）在任意实际多项式代表上的准确行为。复用 Mathlib 标准 monic AdjoinRoot power basis，`blockPowerBasis` 构造真实块的 k-幂次基、`blockPowerBasis_apply` 逐基核对为实际多项式商类。
- `blockHomologyEquiv_symm_proj` 核对前一实际核像商与块等价（[TruncatedPolynomialPeriodic](TruncatedPolynomialPeriodic.lean)）的逆正是实际核代表映射后取商；`homologyPowerBasis`、`homologyPowerBasis_apply`、`homologyPowerBasis_repr` 为一般真实核像商给出实际基及每个值的实际 x^(b-h+i) 代表。 `scalarLinearEquiv_apply` 验证实际限制标量后的底层值，`basisTransport` 与 `basisTransport_rep` 构造并核证沿真正比较映射传回的实际 k 基，逐值保留既有代表。
- 对实际 m=8、a=6、B=M₅，`exercise_mul_six_zero` 真乘法 x⁶ 在 B 上为零，`exercise_mul_two_kernel` 真 x² 核为 x³B。`exercise_high_boundaries_zero` 高幂次真实商的 incoming x⁶B=0，`exercise_low_all_cycles` 低幂次真实商的 cycles=B、incoming 为定义中的实际 x²B。
- `exerciseHighBasis` 及其 `repr` 为实际 x³B/0 的真正 k 基，用任意 i:Fin2 逐项核证代表 x^(3+i)，即 x³,x⁴。 `exerciseLowBasis` 及其 `repr` 为实际 B/x²B 的真实 k 基，代表 x^i，即 1,x。
- 四个 `exerciseExtOddComparison`、`exerciseExtEvenComparison`、`exerciseTorOddComparison`、`exerciseTorEvenComparison` 是实际 derived Ext/Tor 比较（任意正次数 n+1），分别映到上述高、低、低、高商；四个相应 `Basis` 定义严格使用已核验的 `basisTransport` 沿实际比较传回实际 k 基，代表关系由其通用定理 `basisTransport_rep` 和具体 quotient `repr` 证明保证。因此真实 Ext/Tor 对应代表正奇/偶恰相反。
- `exercise_positive_ext_dim`、`exercise_positive_tor_dim` 证真实正次 k 维数为2；`exerciseZeroExtIso` 由实际零次 Ext 核、`exerciseZeroTorIso` 由真实零次 Tor 余像与 x⁶ 真乘法为零得到两者实际等价 B。通过 [TruncatedFiniteSumExtTor](TruncatedFiniteSumExtTor.lean) 真标量限制及块维数证明（WorkResult 树 d6f2b7d9add3847d55ac3f7b9d83fb9038f9ec7b），两者实际 k 维均为5。

仅计此一项独立练习与配对题解，不重复计前一通用20.2或任何其他练习。38 个声明通过实际 pinned Lean、精确来源及允许标准公理 replay。未改旧模块、共享入口、教材或题解。
