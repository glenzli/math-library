# 第43章练习43.1：模七立方指数和与三次 Gauss 和

[题面](../../../books/classical-number-theory/43_diagonal_projective_hypersurface_counts_and_character_tuples.md) 79–83 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 2212–2226 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原题及原配答结论完整对应：原生模七标准加法特征标及真实 ζ=exp(2πi/7)，负一处取 ζ 的逆元；全部七个域元素的立方值与每个立方根纤维严格计数，零一原像、一和负一各三原像，直接算得实际指数和 1+3(ζ+ζ⁻¹)。原生三次乘法特征标 χ 及其真正平方 χ² 都非平凡且互异，二者的逐点和在零处为0、正负一处为2、其他全部四个非零处为−1。此前完整三次特征标分类 extensionCubic_char_classification 已独立严格核验（见 CubicExtensionZetaSeven），不在本项重复计数。原生加法正交性给出真全域和为零；将两原生 Gauss 和逐项独立展开，得到相同显式值及原所需恒等式。仅登记练习43.1这一原题，不声明一般高维计数或提升公式。

[原三次 Jacobi 特征标](CubicJacobiSeven.lean)；[完整三次特征标分类](CubicExtensionZetaSeven.lean)（既有独立证明，仅作为背景出处）。

[来源索引](../../source-anchors/book-classical-number-theory/cubic-power-gauss-seven.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-ex-cubic-power-gauss-seven.md)。
