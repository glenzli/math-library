# Approximation theory — Ch.78 actual positive residue constants and uniform variance order

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 82–89 only.

- 82–89 theorem h-caba5f28ba2fb5c5: 真实归一权重最大公因子、任意余数的非负低权重坐标表示、实际余数首项严格正，以及不遗漏余数类的全序列两侧方差一致量级。 严格证明 gcd(M,各低权重的gcd)=1：任何共同因子同时整除所有最大权重和低权重，所以整除真实 iGCD=1。对任意有限正整数权重以真正有限 gcd 归纳、整数 Bézout 等式产生完整权重线性组合；乘r后逐系数取非负模M代表（真实 Int.emod.toNat），再按已验收的 i_cost_group 去掉最大权重坐标，得对任意r存在真实非负低指标u、a(u)≡r。用t=0，真实F_0=1且E(u)>0，单个非负项下界实际限制类的可和 tsum，故 C_r>0。J空时由真实gcd和空指标积有M=1,a=0,E=1，对应0余数正项。对全部有限余数0,…,M−1，以真实严格正 C_r 的最小和最大值构造统一正下上界；各真实余数滤子的极限通过有限交合并为原全序列 atTop，L≥1时利用 L^(m−1) 与(1+L)^(m−1)最多相差2^(m−1)得到实际 S 的双侧常数。原真实各余数精确首项已验收。L89 指向下一节不同常数的示例，具体(1,2)数值留给 L93–119，不预称已证。
