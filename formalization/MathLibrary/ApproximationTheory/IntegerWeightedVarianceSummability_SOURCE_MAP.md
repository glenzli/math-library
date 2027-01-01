# Approximation theory — Ch.78 actual residue variance summability

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 55–61 only.

- 55–61 theorem h-46c6d7c0f4e68521: 真实低权重坐标因子的精确几何衰减、零项等式和非负可和性，以及 E(u)、F_t 联合主控权重的全无穷索引可和性。 直接定义低权重坐标因子 e_i(n)=2^(−2n)h_n·2^(w_i n/M)，沿用真实新增节点数 rHn(0)=1、rHn(n)=2^(n−1)（n≥1）；实数幂严格计算得到 e_i(n)=1/2·2^(−(1−w_i/M)n) 且 e_i(0)=1。低权重坐标 w_i<M 且 M>0 保证几何公比严格介于0与1，故坐标级可和；使用有限盒覆盖每个有限索引集、真正有限乘积的和展开和坐标 tsum 统一上界证明任意有限坐标数（含空坐标）的乘积可和。实际 E(u)=∏e_i(u_i)>0；上一模块 F_t 的定义与已验收第77.1节实际系数平方可和性完全一致。利用非负实值乘积求和证明整个真实 (u,t) 空间 E·F 可和，不仅是预算截断或代理序列；不提前宣称余数极限。
