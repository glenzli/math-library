# Cyclic six degree-zero transfer

- Exact source: [books/homological-algebra/17_cohomology_transfer_and_double_cosets.md:72–76](../../../books/homological-algebra/17_cohomology_transfer_and_double_cosets.md#L72-L76), SHA256 `d23d2fd623e2811d4c29f3680eba10c46215e802f920da84c93537e9cb7229bb`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:524–532](../../../books/homological-algebra/SOLUTIONS.md#L524-L532), SHA256 `05ce6b7264947b05af7779cecf072d8c0689576ef929a92a004845c305370029`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; the complete marked blocks and chapter context 1–29 byte-identical in current tree.
- Context SHA256: `f88587c6bbdcdaf58212a63689dceb46dce5cf3020818e7617064012fe5b79ae`.
- Exact dependency `GroupCohomologyTransfer.lean` SHA256 `f714782007ce69a689627574171cd39f8abec17da1dddbada0fcb30e74b2231b` (HEAD and current match).

## Mathematical scope

原题72–76行、完整题解524–532行及转移定义和指数公式上下文1–29行于固定 HEAD、独立审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前源逐字一致。G=Multiplicative (ZMod 6)，t=1 的加法包装；generator 证明 t 生成整个群，K 实为 zpowers(t²)，K_eq_even 证明恰为偶数子群。ρ 是真实线性表示，t 交换整数双坐标、K 平凡；invariant_G_iff 精确刻画对角，invariant_K_all 证明全模固定。cosetRep_bijective 与 cosetEquiv 核验 G/K 恰由 1,t 代表，index_two 证明指数2。通过 Mathlib H0Iso 得真正 H⁰ 分别与 ℤ、ℤ² 的坐标同构；res0 是真实 groupCohomology.map K.subtype，restriction_diagonal 以其自然性核证限制 u↦(u,u)。fromFixedK 是从平凡表示到 K 固定系数的实际等变增广因子；norm_formula 在真正左陪集上应用已核证 transfer 的定义计算 m+tm。norm 从 transferLinear 施加给增广因子再取第一坐标定义，并不预设 a+b；cor0 经真实 H0Iso 和 norm 得真正 H⁰ 的线性映射，transfer_actual_norm 证明它实际等于全双坐标陪集范数，transfer_augmentation 证明与任意增广前复合的真实交换性，故在零次增广因子实现教材公式；cor_res 对每一真实 H⁰ 元证明 cor∘res=[G:K]·id。固定复用 GroupCohomologyTransfer SHA256 f714782007ce69a689627574171cd39f8abec17da1dddbada0fcb30e74b2231b；不额外声称与此前 groupTransfer 任意分解比较构造的定义性/形式化同一性，或新的高次转移结论。

## Verification

All 43 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom replay: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. See the machine-readable source index for exact declaration-level checks. Only this module and the two source records are owned; no shared files, commit, or push.
