# Approximation theory — Ch.76 actual independent common-node noise moments

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source7–17 only.

- 7–17 theorem h-575194d2b2d0ffcc: 任意真实概率测度、每个真实公共网格不同节点复用一份二阶可积实中心噪声；同原真实稀疏规则实权重观测均值为原规则，方差=Σ a_x² Var ξ_x（两两不相关充分；真实两两独立推出不相关），同方差σ²即σ² S_{d,L}，各方差≤σ²给上界。 使用真实有限网格合并权重与原oA映射，实际概率测度Bochner积分和Mathlib协方差/方差，证明有限和协方差交叉项消去；显式MemLp 2确保数学有限二阶矩，实随机变量；不计后续平方和分层公式与Ex1。
