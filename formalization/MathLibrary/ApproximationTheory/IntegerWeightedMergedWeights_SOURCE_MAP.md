# Approximation theory — Ch.77 integer weighted actual merged node weights

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 17–22 only.

- 17–22 theorem h-b6430776d46643fb: 真实整数加权公共节点权重由未加权最小层指数与剩余加权预算的全部实际有限差值权重积和给出，真实稀疏规则逐公共节点合并。 沿用实权重规则的真实xWeight及整数索引iIndex、最小层H_j。对实际张量差值逐坐标应用g_normalized_all：不足最小层时对应项为零，其余项因子为2^{-|j|_1}。对全部满足加权预算且l≥j的实际层号以u=l−j作双射，真实加权Nat成本可加，故恰好是剩余加权预算的完整有限指标集；无任何遗漏、代理或额外相消。另核对真实一维gV与形式幂级数V的有理式以及真实规则作用于节点指示函数所得同一权重。仅覆盖L17–22，不宣称后续多维生成函数、指数衰减或噪声渐近。
