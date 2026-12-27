# 截断多项式模的周期分解与各次 Ext/Tor

来源：《同调代数》第 20 章 [第 20.2 节](../../../books/homological-algebra/20_truncated_polynomial_module_blocks_and_positive_ext_tor.md)，命题 20.2（正次数公式）（固定修订 a99e7bc2e3f528851348342fc0d1f2149416eae6，27–46 行）。与已审校结果 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）同一章字节，章 SHA-256 为 992ebbbdbc7731bfc47aeed6a0bf9cce26e6f2dba754e6654ab03ff451a79c1a；该章没有稳定 h-* 锚，按已审校固定修订和原文区间索引。

[Lean 源码](TruncatedPolynomialPeriodic.lean) · [局部来源索引](TruncatedPolynomialPeriodic_SOURCE_INDEX.jsonl)

## 证明对象与数学语义

- Trunc 是实际商环 k[X]/(X^m)，x 为 X 的实际剩余类；Block a 是实际 R-模 R/(x^a)，不是只在未截断的多项式环上计算。所有参数为任意域 k、自然数 m,a,b；a,b≤m 时适用全部原文条件 1≤a,b≤m、m≥2。对更一般的端点，证法亦有效。复用已发布的 PolynomialCyclicTor 中幂次整除引理，而不重复 Mathlib 的基本商模和范畴同调工具。
- regularMul_exact 在 R 上验证每两段互补幂乘法确实正合；periodicResolution 构造 Mathlib 真实的 ProjectiveResolution (blockObj a)，每个项均为 R，增广为商映射，第 i+1 次降次数微分为 x^a（i 偶）或 x^(m-a)（i 奇），逐次证明准同构与投射性。regularHomEval 与 tensor_mul_comm、hom_mul_comm 分别核对真实 Hom/张量的变换及乘法微分，避免将想要的同调公式作为假设。
- blockMul_kernel_eq_range、blockKernelRep_surj、blockMul_range_proj 精确证明 M_b 上的核为 x^(max(0,b-h))M_b、像为 x^h M_b。blockHomologyRep_kernel 和 blockHomologyEquiv 在实际核/像商上构造一个满射并确定其精确零核理想，得到 R-线性同构，不依赖仅有向量空间维数相等。complementary_ell 与 complementary_ell_swap 核对截断指数确为 min(a,b,m-a,m-b)。
- positiveTorQuotientEquiv 是 Mathlib 正次 Tor'（分解第一变量）对实际周期投射分解的同调，与教材 Tor 的核/像商建立 R-线性同构；positiveExtQuotientEquiv 使用 Mathlib 真实 R-线性派生 Ext，Hom 反转微分的方向。torOddQuotient、torEvenQuotient、extOddQuotient、extEvenQuotient 明确固定原文正奇偶次数相反的公式。positiveTorEquiv 和 positiveExtEquiv 证明所有正次数（i+1, i 任意）线性同构到 Block ℓ，positiveTor_zero_of_free 与 positiveExt_zero_of_free 证明在 a=m 或 b=m 时实际对应对象的底层类型是单点模。
- zeroTorEquiv 使用周期复形零次的实际同调及余核识别为 B/x^aB；zeroExtEquiv 使用 Hom 上同样实际零次同调及核识别为 ker(x^a:B→B)；ordinaryHomEquiv 构造普通 Hom_R(M_a,B) 在生成元 1 上取值的线性等价，zeroExtHomEquiv 组合为实际 Ext^0 与普通 Hom 的 R-线性同构。
- 这次覆盖命题 20.2 的全部陈述；旁边定理 20.1（有限模链分解）、20.3 的稳定 Hom 比较、章节后的练习及示例并未声称已证。商模块同构属于原文命题的结论，证明使用精确消去理想的构造而非原文按幂基直接数维数的推导，不额外把维数计算的证明细节称为独立教材对象。没有修改已有模块、共享入口或教材正文。
