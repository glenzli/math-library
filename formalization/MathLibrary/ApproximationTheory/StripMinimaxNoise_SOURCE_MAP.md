# Approximation theory — Ch.68 genuine strip minimax and sharp noise exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Three groups: §68.1, §68.2 and paired exercise1. Actual algorithms to continuous functions on compact target subtype; all admissible data/true functions and infimum; actual ± witnesses and full real-axis version, exact exponent and rate including δ=M. Does not count finite-grid lower bound or eventual upper rate. No shared entry change.

- 5–28 theorem h-2575acda51409243: 真实 Fin N 样本和复有界噪声向量，任意算法输出目标闭矩形上的连续函数；E(A) 为所有实际先验/允许噪声/目标点的 supremum，E_* 为全算法 infimum。相同数据 ±f 的两误差和≥2‖f‖_b，从而任一算法与 minimax 下界 ‖f‖_b。 使用真实紧矩形连续输出及 ENNReal 上确界（任一算法整体不一定有限）；实际目标函数最大模由紧性取得；真实任意算法、连续目标函数、非线性且无解析输出要求；两点评估、三角不等式、整体最坏误差和 infimum 精确。零函数输出可获 M 上界，且 θ∈(0,1)。
- 30–45 theorem h-8b2a875db1bb458c: 对 0<δ≤M,0<b<a，实际 k=ceil(a⁻¹ log(M/δ))。真实 f_k 与 −f_k 的整实轴模≤δ，闭目标带范数 M e^{−(a−b)k}，所以有限样本与全部实轴带噪 minimax 都≥e^{−(a−b)}M^(1−θ)δ^θ。 复用已严格核验的真实整周期单项式和先验；闭矩形上明确取 z=−bi 精确取得最大模；相反噪声在所有允许数据模型产生全零；保持 δ=M 时 k=0，整数据模型也纳入真实误差与全算法下界。
- 120–124 exercise h-9d6e29a444c885dc: 复用真实两点不等式；对整数 ceil 选择真实指数见证，明确证明 k≥L、k<L+1，实轴模≤δ，M^(1−θ)δ^θ=M exp(−(a−b)L)=M^(b/a)δ^(1−b/a)，得到精确常数与全部数据不能改善。 实对数、指数及自然数 ceil 保留 δ=M 边界，严格不增设额外正 δ 比例；实际 qWitness 先验、目标幅度与全零噪声数据由主定理给出。
