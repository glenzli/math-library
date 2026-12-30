# Approximation theory — Ch.70 tensor grid minimax

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Source lines63–85 and exercise3 lines131–135, answer3815–3825. Real finite tensor-grid data and arbitrary algorithms; exact constant and cosine ambiguity witnesses, actual supremum and infimum, both original bounds. No shared entry change.

- 63–85 theorem h-cf9e16d9ed2cf498: 真实有限张量数据、任意非线性算法输出复积分、真实先验及噪声 supremum 与全算法 infimum；±δ 常数和真实方向余弦 g_i/−g_i 相同零观测，模界、归一积分、精确 M/(1+cosh(a_iN_i)) 下界；选择最慢方向，得到固定网格半倍联合 max 下界与原 (1+C) max 上界。 真实复值整个管状区域、积分对称性、真实盒Fubini逐方向、最坏误差以扩展非负实数表示允许任意算法；只依据固定均匀张量网格，不推广任意点集或自适应。
- 131–135 exercise h-1312d87ed56e9a46: 完整配对：常数噪声不可辨识与单方向余弦无噪声不可辨识；真实积分 M/(1+cosh(a_iN_i))≥M/2 exp(−a_iN_i)，任意算法的下界，取最慢方向与噪声合并。 真实原函数、样本、模界和归一化积分，不将任意算法转为特定线性估计器；显式全算法量词和 minimax。
