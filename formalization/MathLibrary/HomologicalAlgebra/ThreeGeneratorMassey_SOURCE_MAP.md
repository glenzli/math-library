# Three-generator exterior algebra Massey product

- Exact source: [books/homological-algebra/38_triple_massey_cosets_and_formality.md:90–94](../../../books/homological-algebra/38_triple_massey_cosets_and_formality.md#L90-L94), SHA256 `a4d25a9e573301e22adf4057c188344c2d0e19c81465c9a815ad8f2afb27629a`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:1357–1361](../../../books/homological-algebra/SOLUTIONS.md#L1357-L1361), SHA256 `407250d85eb9c13145d687cbff3c51b264c24594df8df3c83ff5a751df469f8d`.
- Fixed Git revision: `ad780715bff107d9647299504c9b90de032827f4`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: books/homological-algebra/38_triple_massey_cosets_and_formality.md:5–23: `eef4b8b7853814387e16e1a55b3b52142653db2abe0ce5013af8fa6c4601711d`, books/homological-algebra/38_triple_massey_cosets_and_formality.md:59–78: `9fe7cde8609d47f8ba109b4991bc7d41665142903f9c57bd21e167fd27a6443e`.

## Mathematical scope

原题90–94、配对答案1357–1361、定义/符号及外代数计算上下文5–23、59–78在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。V=Fin3→ℚ，A 是真实 Mathlib ExteriorAlgebra ℚ V，Grade 是真实各外幂齐次子模，B 是由真实外幂基合并而来的有限子集索引外代数基。basis_single/pair/full 等证明真正零至三次基元与实际生成元及外乘积一致；grade_span 将真实次数子模等同相应基元张成；degree3_span 证明 abt 是唯一三次基元。d 是真实线性映射 B.coord {2}·ab，精确验证 da=db=0、dt=ab、各其余基元微分为零、平方为零及增度1。parity 是逐基元乘 (−1)^次数的实际线性映射；basis_product_intersect/disjoint 使用真实外代数乘法和排列符号，basis_leibniz 逐情况证带符号 Leibniz，leibniz 通过真实基的线性张成扩展至整个代数，parity_homogeneous 与 graded_leibniz 证任意齐次元完整 Leibniz。d_away_degree_one 证非一次微分为零；cycle1_expansion 证明一次闭元恰张成 a,b；Cycles/Boundaries/BoundaryInCycle/H 定义真实次数核、前一次微分像和实际同调商，boundary_is_cycle 证平方零使像落入核。boundaries2 精确证二次边界=ℚ·ab，boundaries_zero 证一次、三次边界为零；class2_nonzero 通过实际外积基坐标证明 [bt] 非零，class3_nonzero 通过真实 abt 基非零且三次边界零证 [abt] 非零。multiplyFromCycle/mul12FromCycle/mul12 使用闭元次数乘法、真实商映射 liftQ 和一次边界为零的真实同构构造 H¹×H²→H³ 的实际同调乘法；first_product/second_product/both_products_nonzero 证明两个目标乘积精确为 [abt]、−[abt] 且非零。cycle1_product_boundary/degree1_classes_product_zero 证任意一次同调类乘积为零。DefiningSystem 包含全部真实次数一原像 du=ba、dv=ab，masseyValue 是式(38.1) 的实际二次闭元；baseSystem 取 u=−t、v=t，base_value 证其为 2bt；all_values_boundary_difference 对任意原像，由 u+t,v−t 是一次闭元、其与 b 的乘积为边界，证明任意取值与基值差在实际二次边界中。一次边界为零确保原一次类代表不变；all_values_same_class/base_class/full_massey_singleton/massey_excludes_zero 证明完整取值集合恰为 {2[bt]}，不含零。此为完整具体习题及配对答，未计一般 Massey 自然性、一般形式性分类或完整 DGA 的其他三元运算为已证。

## Verification

106 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
