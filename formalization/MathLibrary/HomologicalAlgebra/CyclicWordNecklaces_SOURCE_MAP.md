# Cyclic word necklace counts

- Exact source: [books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md:81–85](../../../books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md#L81-L85), SHA256 `e659c3ceb29c77955948c1d4250cdef9ac49e66194b28c2fe8da3ddac6503cb8`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:918–922](../../../books/homological-algebra/SOLUTIONS.md#L918-L922), SHA256 `4cae6e787831960214e86a7ffea1d787888a19138d8c7e8b90a8aea12a3cf7cb`.
- Fixed Git revision: `7621936fbbd8f09ab4e04d8917a0198a96bfbf5c`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: 40–44: `2509753be468203aad0c20d174349f0a4b7c3a7df4fe152974d467ca21d8a61c`.
- Standard Mathlib reuse: `ZMod.addOrderOf_coe`, `Nat.card_zmultiples`, `AddSubgroup.index_mul_card`, `AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup` and standard finite cardinality APIs.

## Mathematical scope

原题81–85、配对解答918–922及旋转轨道语境40–44在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。Word m d 是真实 m 个循环位置 ZMod m 到 d 字母 Fin d 的函数；rotationAction 以 (j+w)(i)=w(i+j) 定义真实加法群作用并验单位与复合公理，Necklaces 为真正 Mathlib 加法群作用的轨道商。PositionCycles 是 ZMod m 按 j 生成子群取实际商，cycle_eq_iff 证明两个位置处于同一循环恰当相差一个 j 的整数倍。fixed_constant_on_cycles 通过真实不动点条件及其整数倍旋转证明固定词在每循环内取值恒定；fixedWordEquiv 给出实际固定词与循环位置商上字母赋值的双射，构造双向函数并验左右逆。positionCycleCount 用标准 ZMod.addOrderOf_coe、Nat.card_zmultiples 和真实子群指标乘积定理，证明 j 生成子群的阶 m/gcd(m,j)，故位置循环数正是 gcd(m,j)。fixedWordCount 由真双射得到 d^gcd(m,j) 个固定词。necklace_count_mul 直接复用 Mathlib AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup（标准 Burnside 引理），将其真实各旋转项代入精确固定词数，再通过 residueEquiv 与 residue_sum 把 ZMod m 求和重编号为 0,…,m−1，证明准确的整数乘积公式；necklace_count 仅在自然数计数中除以正整数 m。binary_four_fixed_counts 对实际四个旋转分别得 16、2、4、2，binary_four_necklaces 得真正轨道商有6个元素；从未假定系数域或在域内除以4。完整源题及解答，不重复标准 Burnside 证明，不将独立的 Hochschild 同调比较计作已证明。

## Verification

21 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
