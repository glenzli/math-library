# Approximation theory — Ch.72 true worst error order of this sparse rule

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent original source lines37–43; no exercise claimed.

- h-4008d99e9c973a83: 定义真实函数类为满足原 mixed Fourier 系数界的绝对级数所代表函数，实际积分与实际 A_L 的误差集合非空有上界，其真实上确界 xWorst；固定 d>0,s>1 的显式正双边常数，对全部 M≥0、L≥2d 将该规则最坏误差夹在 a M(L+1)^(d−1)2^(−sL) 与 b M(L+1)^(d−1)2^(−sL)；下界由真实实余弦成员实现，不声称全算法最优。 csSup_le 与 le_csSup 严格处理真实误差集合的非空、有界属性；复用实际已验证 pK 上界和已验实余弦下界，Mathlib 二项系数多项式界给固定正维足够大的双边常数；结论明确仅 A_L 而不比较其他规则。原书 M>0 已包含。
