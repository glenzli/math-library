# 第44章练习44.2：三字符元组的奇数维数符号与 Fermat Jacobi 倒根

[题面](../../../books/classical-number-theory/44_diagonal_hypersurface_extension_zeta_and_parity_factors.md) 67–71 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 2276–2290 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原题与配答完整验证：真实系数向量 (1,1,−t)（t≠0）及真实乘法特征标三元组 (χ,η,(χη)⁻¹)，对原非平凡字符条件及 χᵐ=ηᵐ=1，证明每个三元组字符非平凡、m 次幂为一、总积为一，第三个由总积为一唯一决定，原生逆字符逐点等于共轭。令 θ=χη，原生乘法性给 θ(−1)²=1。利用真实模 p 标准本原加法特征标与 Mathlib 原生逆字符 Gauss 乘积定理，精确导出 τ(θ)τ(θ⁻¹)=θ(−1)p；原生 Jacobi 乘积恒等式给 τ(χ)τ(η)=τ(θ)J(χ,η)。真实 Fin3 权重 β 在前两系数1及第三系数−t下展开为 θ(−t)τ(χ)τ(η)τ(θ⁻¹)/p；代入两项恒等式并消去非零 p 及 θ(−1)²，得到 β=θ(t)J(χ,η)。真实 α=(-1)³β 精确等于−θ(t)J(χ,η)，与前文已定义的 quarticFermatAlpha（同一通用 Jacobi 倒根表达式）相同。原底域恒等式，不声明一般提升或扩域点数。14 个具名标准公理声明经独立导入审计严格一致，全题一项。

[Lean 模块](DiagonalCurveParity.lean)；[既有 Fermat Jacobi 倒根](QuarticFermatJacobiNumerator.lean)。

[来源索引](../../source-anchors/book-classical-number-theory/diagonal-curve-parity.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-ex-diagonal-curve-parity.md)。
