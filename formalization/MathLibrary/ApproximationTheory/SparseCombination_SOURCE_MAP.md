# Approximation theory — Ch.72 true tensor differences and alternating shell combination

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source lines47–64. Constant exactness and exercise2 belong to following batch.

- h-b24c3bcc3cfaf789: 真实任意逐坐标张量梯形 Q_j，零以下层权重为零；实际差值张量逐坐标展开为合法坐标子集符号项；实际有限双层总和按 j=ell−ε、ε子集的双射精确重组；取 |ε|≤L−|j|，真实 yCoeff 的基数分组等于截断交错二项式，正维下 m<d 时为 (−1)^m binom(d−1,m) 否则零；得到原最外至多 d 壳层真实组合式。 对任意实际 f 的 finite sample weights 在共同嵌套矩形上零延拓，逐个乘积展开并严格剔除越界负层；实际 Sigma 有限和的双射重索引而非预设系数，按子集基数精确计数并直接复用 Mathlib Int.alternating_sum_range_choose。原组合上限 L，左界 max(0,L−d+1) 用自然数 L+1−d 表示；66行常数精确性、完整习题2及其具体 d=3 示例另批。
