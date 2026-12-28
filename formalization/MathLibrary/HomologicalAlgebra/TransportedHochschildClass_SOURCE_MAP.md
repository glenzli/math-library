# Transported genuine Hochschild class of minimal structures

- Exact source: [books/homological-algebra/32_hochschild_insertions_and_minimal_a_infinity_coordinates.md:83–87](../../../books/homological-algebra/32_hochschild_insertions_and_minimal_a_infinity_coordinates.md#L83-L87), SHA256 `aa239427cd62fd8b3b54e278f02cbc7fc892fc252191c2217a784e0c36f25c1d`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:1165–1169](../../../books/homological-algebra/SOLUTIONS.md#L1165-L1169), SHA256 `06bf8f37b7327afe16d3856d522820bd1db8b446493139dbf16a28b534241d5c`.
- Fixed Git revision: `96395b168273235e21ab5388e22c087db8c951b2`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked stem/answer and relevant context byte-identical.
- Definition-context hashes: books/homological-algebra/32_hochschild_insertions_and_minimal_a_infinity_coordinates.md:7–47: `de51d277a96d4e4ebb929b0483ecfb9c0f4858d6233234e10fbf440b1954c70c`.
- Dependencies: pinned Mathlib and previously independently accepted LeadingArityInvariance, exact module SHA256 f7ee175abafe7111e65f492f132f9d97e3d7dc1552e9e076663bf4d59f7f9d92.

## Mathematical scope

精确原题83–87、配对解答1165–1169及实际非空张量词、分块、插入、Hochschild商和低元数定义7–47与固定Git base、独审R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前Git及工作树逐字一致。复用此前独立验收的真实非空张量幂直和TC、正长度composition、F和B，实际 Composition 2/3/4 全部2/4/8项逐一枚举，FB/B′F和B²长度一投影推导二元、三元态射等式，以及二元悬移结合与三元闭合。对任意真正向量空间运用真实多线性映射，按源式在全词TC上线性插入的带符号commutator取实际投影定义D2raw/D3raw，线性性、逐元素公式、实际δ₃δ₂=0的带符号计算与分次封闭性均独立证明。以真正齐次基β和任意维数的分次子空间G定义实际次数子空间，Parity是实际Koszul号线性算子。cycles为真实次数一三元子空间与δ₃核的交，intoCycles真实δ₂映射入核，boundaries是实际像，Hochschild是真实Submodule商。MinimalH是真实最小一元零微分的ker(0)/range(0)，故由onMinimalH的双射证明first双射，并用LinearEquiv.ofBijective构造真正F1同构e，未假定F1=identity。前提F为度零分次态射、其线性上同调同构作为分次同构，使用实际e/e⁻¹保存齐次子空间的性质，与原题分次同构一致。pull是实际逐输入施e、逐输出施e⁻¹的所有元数多线性运输，pullEquiv及pullGradedEquiv证明真线性等价，parity_transport和δ₂/δ₃的交换方程证明真实Hochschild微分不变。binary_transport和ternary_transport由实际F/B态射式推导运输后二元相同与三元差=-δ₂(e⁻¹∘F₂)，不是把结论写成假设，b3_closed和transported_b3_closed证明两项都在真实核中；class_compare把二元相同和两三元真商类相等同时证出。pullCycles给真核线性等价，pull_intoCycles及pull_boundaries证明实际像在运输下相等，pullHochschild由Mathlib Submodule.Quotient.equiv构造真正诱导商线性等价。仅证明本题明确低元数结论及对应真实商运输，不声称一般A∞余代数扩张或任意元数的坐标比较结论。

## Verification

124 named Lean declarations compiled with actual Lean 4.29.1 and pinned Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, shared edits, commit or push.
