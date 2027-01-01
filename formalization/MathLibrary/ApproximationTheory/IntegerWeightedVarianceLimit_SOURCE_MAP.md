# Approximation theory — Ch.78 actual variance residue limit

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 65–80 only.

- 65–80 theorem h-9f97826ecb644fdb: 实际余数子序列的非平凡趋向无穷滤子、真实 q/L 极限、原 b_{m,q}/L^(m−1) 逐点极限与一致主控界，并对实际归一化方差 S 完整应用无穷和支配收敛。 对任意余数r定义真实 atTop 与模 M 同余类主滤子的交，借实际无穷进位序列 r+Mn 证明非底滤子；余数允许的固定(u,t)最终满足预算，沿实际商 q=(L−a−t)/M 证明 q→∞ 及 q/L→1/M。直接复用已严格验收第75章 L73–79 的真实新增点数归一 b_{m,q}=pB m q、r_B_limit 与 r_B_upper；非代理，得到真实 2^(−m)/((m−1)! M^(m−1)) 逐点极限，预算或余数不满足时真实项置零，统一由 rU(m)2^(m−1) 控制。实际 E,F 联合主控权重为上一模块全无穷索引求和；严格有限盒补零验证原归一化 S 等于这组项的 tsum，将 Mathlib 无穷和支配收敛直接作用于真正 E·F·b_{m,q}/L^(m−1)，得到原文各余数真实 C_r（只求对应余数的 E·F 乘 K）。另证明余数权重可和，不提前宣称 L82起各余数严格正或全序列量级。
