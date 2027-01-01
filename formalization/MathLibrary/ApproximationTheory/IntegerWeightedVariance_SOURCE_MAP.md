# Approximation theory — Ch.78 actual weighted independent noise variance

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 7–14 only.

- 7–14 theorem h-b3da8c3cc264bc4b: 真实整数各向异性公共网格每点一次中心独立同方差噪声：实际方差σ² S，S为真实合并平方权重按最小坐标层的正密度有限和。 沿用真实iRule/iGrid/iWeight；真实实函数观测规则复数嵌入严格等于原求积规则在实输入的值，中心化观测差真实有限线性和，实际概率测度中独立L²噪声协方差为零，方差对真实有限和按各点权重平方累加，中心均值保持，得到同方差σ²S。唯一最小坐标层给出互斥实际网格分割；真实每格实际节点数∏h_j，权重平方2^(−2|j|₁)c²，合并乘积成∏2^(−2j_i)h_{j_i}，加权层q只用于c的剩余预算而非点权指数。结论对全部正整数权重成立，故覆盖原文gcd=1规范权重；仅L7–14，暂不宣称之后的最大权重分解或周期首项。
