# 截断多项式块的实际 Ext¹ 与稳定 Hom 比较

来源：《同调代数》第20章 [20.3 节](../../../books/homological-algebra/20_truncated_polynomial_module_blocks_and_positive_ext_tor.md)，固定修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 52–56 行。整章 SHA256 992ebbbdbc7731bfc47aeed6a0bf9cce26e6f2dba754e6654ab03ff451a79c1a，与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）及当前工作树逐字一致。

[Lean 源码](TruncatedStableHom.lean) · [局部来源索引](TruncatedStableHom_SOURCE_INDEX.jsonl)

## 20.3 独立正文结果完整证明

- 实际 R=k[X]/(X^m) 与 M_a、M_b 复用前一已发布 [TruncatedPolynomialPeriodic](TruncatedPolynomialPeriodic.lean)。`syzygyInclusion` 为实际商诱导映射 M_{m-a}→R，精确将 1 送到 x^a；用真实多项式整除等价证明单射，以及接 R→M_a 的实际正合性与满射。 `syzygy_shortExact` 给真正 ModuleCat R 短正合列。
- `finite_free_extension` 对任意有限秩 n 及任意真正的 R 线性映射 M_{m-a}→R^n，逐坐标用互补幂次乘法的真实核像正合性，将生成元的像写为 x^a 乘一向量。定义 R→R^n 真实线性延拓，且以生成元决定循环块映射证明其复合 syzygy 包含恰为原映射。
- `restrictHom_range_iff_factors` 双向证明从 R 限制来的实际 Hom 像，恰好为所有经任意有限自由坐标模分解的实际线性映射。 `arbitrary_finite_free_factor` 以实际有限基将任意有限自由中间模化为这些坐标，证明其确也被该像包含。由此实际稳定 Hom 商中的零类与两个代表相等的充要条件，均严格等价于相应映射（或差映射）经有限自由模块分解。
- `restrictHom_eval` 对每个 R→B 真实线性映射，核对限制在生成元处的值恰为 x^a 乘其在 1 处的值。 `factor_submodule_to_boundaries` 证明整个限制像在真正的 Hom 求值同构下，准确等于 Ext¹ 计算中的 incoming 边界子模。 `stableHomCycleQuotient` 为该真实商之间的线性同构，且 `stableHomCycleQuotient_mk` 核对具体代表的对应。
- `extOneStableHomEquiv` 复用此前实际 derived Ext¹ 及真实周期分解对核像商的比较，得到 Ext¹_R(M_a,M_b) ≅ stableHom_R(M_{m-a},M_b)，不是同维或两个独立循环模块的比较。a≤m 的形式化范围包含原文 1≤a<m；B 亦为原文的真实块。

仅计本节独立结果，不重复计命题20.2，不声称完成 Yoneda 乘法。未改旧模块、共享入口、教材、题解。25 个声明通过实际 pinned Lean 与来源/标准公理 replay。
