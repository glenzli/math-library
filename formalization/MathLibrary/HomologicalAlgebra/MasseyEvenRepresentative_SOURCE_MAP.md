# Massey representative change at degrees 2, 1, 2

- Exact source: [books/homological-algebra/38_triple_massey_cosets_and_formality.md:84–88](../../../books/homological-algebra/38_triple_massey_cosets_and_formality.md#L84-L88), SHA256 `98e91d1edbc43b0b7b43a66e5ab0a9670cf1001a2f0386cb4e8988ba1fdbec3b`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:1351–1355](../../../books/homological-algebra/SOLUTIONS.md#L1351-L1355), SHA256 `c776a3a39c979cbbbec1a924fb373b211da2a082667f676fba5c860309aca3a2`.
- Fixed Git revision: `1e261bb4ef5ab540862d8e65d0623b5ba81c66de`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: books/homological-algebra/38_triple_massey_cosets_and_formality.md:5–36: `47f3001d82b395274c9a9d9d52cb82db1fa43200069513b5de6ab4b37eb9e997`.

## Mathematical scope

原题84–88、配对答案1351–1355、完整相关定义/证明上下文5–36在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。真实任意域 k、结合 Ring A 及 Algebra k A，𝒜 : ℤ → Submodule k A 经 Mathlib GradedAlgebra 具有真实内部直和分次且乘法保次数，不要求交换性。Differential 给出实际线性微分、次数+1、平方零和对齐次元完整带符号 Leibniz。leibniz_degree_two/one 核验偶次正号和一次负号；two_terms_degree_four 从真实分次乘法证明 uc 和 av 均属四次，two_terms_differential 从 du=ab、dv=bc、闭元条件证明二者微分都等于 abc，value_cycle 给出实际闭元。new_last_correct 证明 c+dz 仍是二次闭元，odd_product_differential 证明 d(bz)=-b dz，new_primitive_correct 证明 v-bz 属二次并给出正确的新原像条件 d(v-bz)=b(c+dz)。value_change_formula 直接计算新旧式之差 u dz+(ab)z，boundary_formula 证明 uz 属三次且其微分正为此差。cyclesFour 是实际四次和微分核交子模，boundariesFour 是三次沿微分的像，boundaries_cycles 核验平方零给出包含。representative_change 同时证明合法新原像、两四次闭元、精确差式和实际边界归属；Hfour 是该真实核除以边界的商，same_cohomology_class 与 representative_change_cohomology 直接证明两闭元在真实 H⁴ 中商类相同。覆盖 p=r=2、q=1 的完整具体原题答；不计一般其他次数的 Massey 歧义陪集、不依赖代表和拟同构自然性为已完成。

## Verification

22 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
