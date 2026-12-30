# Approximation theory — Ch.71 actual tensor layer differences

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent lines67–81, exercise2 lines165–169 and full answer3853–3875. Actual finite tensor grid difference weights, factored Fourier response, product bound and exact all-layer geometric upper bound. Remaining identity 82–94 separately. No shared entry change.

- 67–81 theorem h-1e6514d456b214f4: 实际有限 dyadic 嵌套网格权重张量 D_l=⊗ Δ_li；单层权重等于原梯形差，真实多频基函数响应为各方向 Δ e_k 的乘积。由实际 mixed Fourier 绝对收敛交换有限采样，得到 M∏ b_li 和 M C_s^d 2^(−s|l|) 的原界，并证明全部层差绝对可和。 实际 Finset 张量网格与原已验 Fourier 系数类别，用有限权重乘积而非形式抽象符号；无限非负 product tsum 严格分解，几何乘积全层可和，给精确总和上界。矩形差分望远镜和积分极限82–94其余结论另批。
- 165–169 exercise h-2b4a725fc4beeb69: 完整配答：原零层精确和、正层 zeta 显式常数、C_s 统一界，真实差值张量 M∏ b_i 与 M C_s^d2^(−s|l|)，全层绝对可和及乘积几何总和上界。 所有原配答结论用真实 sample weights 和多维 p-series 主控，无预设抽象张量界、无额外未给假设。至少非负 M 已覆盖原 M>0。
