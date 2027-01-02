# 第43章练习43.5：模七三元 Jacobi 和的总积平凡特殊公式

[题面](../../../books/classical-number-theory/43_diagonal_projective_hypersurface_counts_and_character_tuples.md) 103–107 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 2254–2258 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原题与配答完整验证：对真实模七域中的任意三阶非平凡复值乘法特征标 χ（χ³=1），定义实际三元组约束 x+y+z=t 的有限集合及原生特征标积，直接证明真实双坐标求和等价。非零 t 的缩放双射证明 C(t)=J，所有 t 的实际总和通过真三元组按和分组等于 (Σχ)³=0，因此真实零和纤维 C(0)=−6J。实际 Gauss 立方由完整三元组的加法特征标展开并按真实和分组等于 Σ_t C(t)ψ(t)，非零部分利用已验收的平凡 Gauss 和 −1 得 −J，零部分为 −6J，故严格得 J=−τ(χ)³/7。利用已验收的真正非平凡 Gauss 范数 √7 得 J 模 √7；零纤维确实非零。误用总积非平凡的公式时，真实分母 τ(χ³)=−1，所得表达式模为 7√7 且严格不等于真实 J。只登记原指定模七三元 Jacobi 和，不假定或登记一般多元 Jacobi 和公式。19 个具名声明严格检查并独立导入复核一致，只计原题一项。

[真实 Lean 模块](TripleJacobiSeven.lean)；[来源索引](../../source-anchors/book-classical-number-theory/triple-jacobi-seven.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-ex-triple-jacobi-seven.md)。
