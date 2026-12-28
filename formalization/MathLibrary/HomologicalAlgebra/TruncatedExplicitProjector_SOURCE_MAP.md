# Explicit highest-coefficient projector on truncated blocks

- Exact source: [books/homological-algebra/20_truncated_polynomial_module_blocks_and_positive_ext_tor.md:68–72](../../../books/homological-algebra/20_truncated_polynomial_module_blocks_and_positive_ext_tor.md#L68-L72), SHA256 `a46420e23849723ff7dd491d60d80d3e2cd9bd649c8ca9e2b0baded9f0459746`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:637–645](../../../books/homological-algebra/SOLUTIONS.md#L637-L645), SHA256 `e7c06f09bfc40ded77ff1018c7386f7355eec856a158dda98e9b0d6fb0ef2eb2`.
- Fixed Git revision: `1dd6005fc256a32ca1a289facfce3b7d2b1930ec`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: 5–17: `71ed1ed22f15a6a38deb484588c87c454eb817b1b51ec352ddfa4ac653f8a491`.
- Published direct/transitive dependencies exact SHA: TruncatedStableHom `aa945917ec6a52a5a7c81e31c1cddda411ef43b3f07ce20a95b9a23b30cad036`, TruncatedPolynomialPeriodic `717a1ff8ef3e1904839a4d4b460205db4275bf944b660f287dc1692973452569`.

## Mathematical scope

原题68–72、解答637–645及最高系数构造5–17，在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。R 就是已经发表的实际截断环 k[X]/(X⁴)，M₂ 是实际 R/(X²)，M₄=R。q2 是真商映射，j2 是之前证明的由乘 X² 从 M₂ 到 R 的注入。red_coeff_congr 和 block_coeff_congr 直接证明次数低于各截断长度的多项式代表系数不随提升改变；coeffR、coeffB 是在实际商环及商模上定义的这些系数，因此 lambda 恰是教材给定的 [X³]f+[X]g−[X]f。T 是乘 X 的 R-线性算子，T_four_zero、T_cube_v 和 T_cube_v_ne_zero 证明原 r=4；lambda_chain 给出四项 0,0,0,1。projector 是实际 R-线性映射 (f,g)↦f+j₂(g−q₂(f))；projector_representatives 在任意多项式代表上核验 f+X²(g−f)，projector_coeff_formula 对所有 d<4 逐项计算证明它的第 d 个系数恰为 lambda(T^(3−d)w)，故是原证明同一个最高系数投影，不是任意替代截面。inclusion r=(r,q₂(r)) 对 1 的值正是 v，projector_include 是真实左逆，include_range_span 刻画其像恰为 Rv。kernel_iff 对所有原模元素证明 p(f,g)=0 当且仅当 f=−j₂(g)，kernelEquiv 是实际 R-线性同构 M₂≃ker p，而 kernelEquiv_inverse 确认其逆恰是第二坐标；kernel_span_generator 给出实际核恰是 R(−X²,1)。splitEquiv 给出 V≃R×ker p 及真实逆 (r,z)↦i(r)+z，证明分裂。完整源题和配对答案。未将一般20.1有限模链分解计为已证明，亦未重证依赖的标准商模 exactness。

## Verification

38 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
