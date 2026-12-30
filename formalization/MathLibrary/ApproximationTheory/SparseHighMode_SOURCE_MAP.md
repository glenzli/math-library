# Approximation theory — Ch.72 actual high positive layer mode response

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent original lines7–23. Cosine class and lower bound in next independent batch.

- h-10361860c1b5df6a: 总层级 L+1 的全部正整数多指标精确基数 binom(L,d−1)，实际正频率 k_i=2^(ell_i−1) 互异且和负频率不重叠；真实 dyadic 层差响应的坐标子集选择，符号 (−1)^|S|，其余模式差层为零，全部真子集恰进入稀疏截取；真实 A_L 模式及共轭皆为 (−1)^(d+1)，归一实际盒积分均为零。 复用精确正层子类型及 padicValNat_base_pow 逐坐标恢复，真实单位根差值张量与稀疏有限和；子集选择映射单射且穷尽非零支持，证明唯一遗漏全层，真实矩形直接梯形该频率响应0，有限求和因此给恰差一项的原结果。后续实余弦系数构造、下界及完整习题1另批。
