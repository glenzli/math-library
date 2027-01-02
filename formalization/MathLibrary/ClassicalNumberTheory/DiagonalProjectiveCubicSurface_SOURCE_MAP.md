# 第43章练习43.4：真实对角射影三次曲面的六个特征标项及点数偏差界

[题面](../../../books/classical-number-theory/43_diagonal_projective_hypersurface_counts_and_character_tuples.md) 97–101 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 2248–2252 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原题与配答完整验证：在真实模素数域（3∣p−1）原生复值乘法特征标群中，确有三阶特征标 χ，非平凡三次特征标恰为 χ、χ²。四个位置的实际 χ 出现数 k 满足 0≤k≤4，积的指数为 8−k，积平凡当且仅当 k=2；真实指标通过二元选择图一一对应，B₄=C(4,2)=6，且等于 (2⁴+2)/3。对四个任意非零系数，真实三次根纤维及 Gauss 展开、实际四坐标齐次解与非零域标量自由作用的射影商、A−1=N(p−1) 均已给出；直接加法正交及非零参数乘法正交仅留下这六个真实指标。实际射影点数 N=1+p+p²+Σβ；用真实 Gauss 逆乘积与复共轭得到每项 Gauss 模 √p，非零系数逆特征标模1，故每个原 β 模 p。三角不等式对实际射影点数给出 |N−(1+p+p²)|≤6p。不预设一般高维公式，不宣称扩域或提升结论。两个模块51个具名标准公理声明经独立导入复核严格一致，完整原题只计一项。

两个依赖闭合模块：[真实三次特征标指标、纤维及 Gauss 展开](DiagonalProjectiveCubicIndex.lean)、[真实射影三次曲面及偏差界](DiagonalProjectiveCubicSurface.lean)。

[来源索引](../../source-anchors/book-classical-number-theory/diagonal-projective-cubic-surface.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-ex-diagonal-projective-cubic.md)。
