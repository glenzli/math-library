# Approximation theory — Ch.66 discrete Taylor matching rate exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Three exact groups: §66.4, paired exercises4 and5. Genuine finite data recovery, exact natural floor, actual Taylor truncation and aliasing plus noise estimate; sharp matched rate via real log identities. Numerical example establishes all requested constants and sample counts. Existing §66.1–3/paired results reused, not recounted. No shared entry change.

- 80–119 theorem h-88eef57569e4f6a3: 真实均匀圆周 N=m+1 个带噪采样的离散 Taylor 恢复多项式，m=⌊log(M/ε)/log(R/r)⌋，实际次数≤m、闭盘误差三项式以及统一上界 C(r,s,R) M^(1−θ) ε^θ。 固定先验类与噪声精度，证明 floor 样本数范围、真实离散系数只读取 N 个数据，复用 65 章真实 Taylor 截断、混叠及噪声误差。通过实际幂式大小关系控制每项，和 66.2 的必要下界具有相同指数而非精确 minimax 常数。
- 141–145 exercise h-2fc897d3fc990bc9: 固定 r=1/2,s=1,R=2,M=1 的 α=1/4、σ=1/2、κ=2、θ=1/2，真实条件稳定界 √(2ε)、下界 √ε/2 及离散上界 (20/3)√ε；ε=1/256 时 m=4,N=5。 精确实数对数和平方根算术、自然数 floor；复用真实全纯类条件稳定、整圈确定性恢复下界、以及实际离散恢复误差边界，而非只算常数。
- 147–151 exercise h-7334b0cb79e56583: 给实际离散 Taylor 三项误差推导匹配上界：σ^N 和 α^N 由 M^(1−θ)ε^θ 控制，1−α^N≥1−α，噪声项由 κ^N 的上界控制；证明恰为 C(r,s,R)。 精确 floor 边界、真实有限样本恢复多项式见主定理；用实对数与指数化等式严格推出偏差和噪声两项边界。连续三圆仅比较整个内盘误差，离散结果提供依 ε 确定有限采样数和具体算法，依赖前章真实 wTrunc 误差。
