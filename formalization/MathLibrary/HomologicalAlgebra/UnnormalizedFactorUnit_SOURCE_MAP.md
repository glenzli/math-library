# Unit of the actual unnormalized factor-set multiplication

- Exact source: [books/homological-algebra/16_group_extensions_and_second_cohomology.md:89–93](../../../books/homological-algebra/16_group_extensions_and_second_cohomology.md#L89-L93), SHA256 `f1cce130cc3d08f264c035954beb86dce95df5a7e08f4ea3b81435889cdca3c2`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:500–506](../../../books/homological-algebra/SOLUTIONS.md#L500-L506), SHA256 `2a08e2851f3cb854e7a32affdcb359d98513535484c8973830499c276398105e`.
- Fixed Git revision: `ebc47ea2cfa2f1144aeccf867b53eae2fee59897`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: 5–32: `d84b3c5f941c471364a439407b465b60bd12667b9644d24ab4e1eb17af33e171`, 34–47: `dd23484ab79b64b6a8011afdb173337e40dd9df7c4195407f0ea83e7a4118c6a`.
- Published direct/transitive dependencies exact SHA: GroupExtensionH2 `4d720a9994829b4e56959759bf2f6dd8a48fb3ab32aa494dd900c22c3a125aef`.

## Mathematical scope

原题71–75、题解478–482及相关5–32群扩张作用、真实二阶条件与规范化和34–47实际群乘法及扩张分类，在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前工作树逐字一致。对真实任意群 G、交换核群 N 及 MulDistribMulAction G N，以乘法记法翻译教材的加法核；constantFactor 是确定函数 c(g,h)=g·m₀，constantFactor_closed 直接将 Mathlib 真正 IsMulCocycle₂ 等式变为 (gh)·m₀ 与 g·(h·m₀) 的群作用恒等式，核验原教材四项抵消。constantCochain_coboundary 代入真实一阶常值链，直接算出它的余边界正是给定 c；normalized_value 将已发表规范化函数应用到该确定 c，逐点证明结果为乘法单位（原加法零），constantFactorClass_zero 通过已证实际 Mathlib H² 余边界分类核验该确定类为真实零对象。题目真正新增要求是未规范化群的坐标单位：Raw 是原来 N×G 坐标的实际乘法类型，Raw.rawMul 逐项正是原式 (16.4) 的非规范化乘法，Raw.rawOne 的真实坐标为 (m₀⁻¹,1)，即加法中的 (-m₀,1)。Raw.direct_left_identity 直接计算 m₀⁻¹·k·m₀=k，Raw.direct_right_identity 计算群作用下的 (g·m₀)⁻¹ 与 (g·m₀) 抵消；不依赖先验群结构或指定归一化单位。Raw.toNormalized 给出明确核坐标转换 k↦k m₀（原加法 +m₀）和反变换，Raw.toNormalized_mul 核验真实原乘法送到已证真正零因子集 Twisted 群的乘法，Raw.rawInv 与 Raw.toNormalized_inv 给实际逆，Raw.rawGroup 建立真实 Group 实例的结合律、单位和逆律，Raw.normalizedGroupIso 给真实乘法同构，Raw.old_coordinate_eq_one_iff 精确证明原旧坐标 (0,1) 只有 m₀=0 才是单位，Raw.actual_unit_coordinate 与 Raw.actual_unit_unique 刻画实际单位且唯一。完整源题和配对解答；未重证一般16.1引理或一般扩张分类，而是明确未规范化特殊乘法及单位这一新数学对象。

## Verification

27 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
