# Approximation theory — Ch.68 exact even-grid sampling lower bound exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two source groups: §68.3 and paired exercise2. Actual scaled sine, exact complex norm-square, target strip maximizer, precise cosh ratio and genuine zero-data minimax lower bound for all nonnegative noise. Reuse genuine minimax and periodic strip, no double-counting earlier source. No shared entry change.

- 47–69 theorem h-65b928bbb62e105b: 实际归一正弦 g_m=M sin(mz)/cosh(ma) 为开带解析且闭带连续的周期函数，源带真实范数正好 M；有限偶数网格全零，闭目标带精确范数 M cosh(mb)/cosh(ma)≥M e^{−m(a−b)}。对所有 δ≥0，真实 minimax 不低于该值。 复用前节真实闭矩形范数和任意算法两点不可辨识下界；精确复正弦范数、边界实际取得、允许零噪声的真实有限数据相同，故精确或有噪样本皆受此独立下限。
- 126–130 exercise h-ce75b8350080ca4f: 实际复正弦模平方展开恰等于 sin²x+sinh²y，缩放后闭带模最大值 cosh(mc) 由 z=π/(2m)+ic 达到；真实目标范数双曲余弦商与指数因子相等且下界 M e^{−m(a−b)}。 精确复三角与双曲恒等式、实数平方比较、目标矩形边界见证，cosh 指数分解与正分母比较；完整复用主定理实际先验及无噪网格不可辨识。
