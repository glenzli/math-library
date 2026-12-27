# 固定作用群扩张与二阶群上同调分类

来源：《同调代数》第 16 章 [第 16.1、16.2 节](../../../books/homological-algebra/16_group_extensions_and_second_cohomology.md)：引理 16.1（任一二阶类可规范化，29–31 行），定理 16.2（固定作用的群扩张分类，35–44 行）。固定修订 a5100d5f45bcba3bda315999df2313a17dbf04b6；章 SHA256 05726b27ac57a4c581eaf8fc9773739afc3759f6e06685ecba27f88317212747，与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）、当前 HEAD 源文件与工作树字节一致。原文无稳定 h-* 锚，按固定修订的精确字节区间索引。

[Lean 源码](GroupExtensionH2.lean) · [局部来源索引](GroupExtensionH2_SOURCE_INDEX.jsonl)

## 引理 16.1：完整证明

- 以交换乘法群 N 表示教材加法群 M，因子闭链条件、单位值、余边界分别采用等价的乘法记号。Mathlib 已有二阶闭链、余边界和真正群上同调的低阶商表示，复用它们而非另行定义一个同名 H²。
- normalize 减去（乘法中除以）c(1,1) 常值上链的余边界，实际证明标准单位处值为一。normalization_preserves_class 证明真正 H² 中类不变，normalized_representatives 由真正 H2_induction_on 证明每个 H² 类有规范因子代表。
- coboundary_cochain_normalized 由两个规范因子在 (1,1) 的值直接推导其任一差上链 a(1)=1，等价于原文 a(1)=0。

## 定理 16.2：完整证明

- FixedAction 精确等价于教材固定共轭作用。Twisted 独立定义乘法，证明结合律、单位、逆，inverse_kernel_formula 还验证原文以 c(g,g⁻¹) 写出的同一逆元公式；Twisted.extension 是真正 Mathlib GroupExtension，含实际核单射、商满射、像等于核；证明规范截面实际因子就是 c、共轭作用正是给定作用。
- 对每个 GroupExtension 由正合性构造规范化截面（不预设同态），factor_spec 与 factor_unique 核验每对元素的唯一因子；factorCocycle 由群结合律及固定共轭证明它闭且规范，recoverExtension 以实际群同态 (m,g) ↦ i(m)s(g) 恢复扩张等价。
- equivalentOfCoboundary 验证教材坐标变换 (m,g) ↦ (m a(g),g) 确为保持核、商的实际群扩张等价；coboundaryOfEquivalent 从任意该等价提取 a(g) 并推导真实余边界恒等式，不把必要条件当假设。twisted_equiv_iff 将实际扩张等价与实际 H² 类相等精确双向连接。
- extensionClass_eq_iff 与 section_independence 证明任意真实扩张之 H² 类与规范截面选择无关，且两真实扩张等价恰当且仅当其 H² 类相等。extensionClass_twisted 证明每类规范代表实现其类。ExtensionClasses 取所有小类型中间群的固定作用短正合 GroupExtension 的实际等价关系的 Quotient；classify_bijective 证明真双射，classificationEquiv 是其显式 Equiv，目标为 Mathlib 的真正 H2 (Rep.ofMulDistribMulAction G N)，不是自定义同名对象。
- extensionClass_zero_iff_split 真正构造及验证分裂 GroupExtension.Splitting 双向判据；extensionClass_zero_iff_semidirect 进一步复用 Mathlib 分裂半直积等价，证明其中作用就是原来给定作用。

Mathlib 的 Rep.ofMulDistribMulAction 转换在通常小类型 Type 上有效，本模块采用该范围，未加入有限性、平凡作用、特定系数或分裂性限制。固定版本 Mathlib 已有 GroupExtension、其等价、分裂半直积及 H² 商，却无这两者之间的固定作用完整分类；本模块补的是这条数学桥。未把循环群计算或后续命题 16.3 一并算作已形式化，也未修改任何教材、共享入口或既有模块。所有索引声明只用标准公理。
