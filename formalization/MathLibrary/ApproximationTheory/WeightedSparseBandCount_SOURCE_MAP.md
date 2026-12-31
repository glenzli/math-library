# Approximation theory — Ch.74 true weighted outer band count and full Exercise2

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source32–47; paired exercise2 source114–118, full solution4130–4144.

- 32–47 theorem h-cc9b077483393c78: 实际任意正实权重和任意选定pivot坐标，将真实外带按其余d−1坐标分解；真实半开区间长度W/w_i，整数点数至多ceil(W/w_i)，真实有限前缀盒和纤维整数秩注入；实际外带点数至多ceil(W/w_i)∏(floor(L/w_j)+1)，继而固定正常数(1+L)^(d−1)，d=1空乘积一。 真实Fin.succAbove拆分实际代价，Mathlib Int.card_Ioc 与实 floor 半开区间的精确成员；以真实前缀与整数秩组成可注入有限积，正权重保证逐轴上界和显式正常数。仅计32–47。
- 114–118 exercise h-b336c973af301da9: 完整配答2：奇偶各2^(d−1)，真实整数系数为允许子集计数差且绝对值≤2^(d−1)；实际外带固定其余坐标所得整数半开区间和逐轴候选盒，精确ceil乘积及固定参数多项式上界，d=1包含。 复用已验 v_parity_card、v_coeff_difference、v_coeff_bound，配合实际外带纤维注入和Mathlib整数区间计数。完整原题114–118与答4130–4144；不计噪声或二维例。
