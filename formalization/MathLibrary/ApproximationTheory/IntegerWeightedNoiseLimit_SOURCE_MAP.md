# Approximation theory — Ch.77 actual deterministic noise asymptotic constant

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 86–93 only.

- 86–93 theorem h-9679aae9d9cc73d9: 整数加权真实归一层计数的固定移位极限、零延拓、统一支配及确定噪声首项常数，真实T与正系数乘L^(d−1)渐近等价。 沿用已验证的实际iRule/iGrid/iWeight/iT和真实实噪声符号赋值、实际有限卷积；对d≥2直接用已经严格证明的整数权重部分分式首项和余项结果，对d=1用已证明的规范权重一维极限；固定t平移归一计数，由实际C=1统一增长界界定零延拓项，逐项极限与可和的系数绝对值使用Mathlib可数支配收敛；由c0=1和K严格正证明真实极限常数严格正以及渐近等价。固定正整数且gcd=1权重，未假设待证计数极限、不改用代理模型、不宣称一般求积规则精度或下界。
