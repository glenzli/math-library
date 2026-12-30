# Approximation theory — Ch.71 positive layer lower, asymptotics, and exact exercise4

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Source lines149–155; exercise4 lines177–181 and full answer3899–3920.

- 149–155 theorem h-a9ace9163201bdbf: 真实稀疏点数的全正层子类型与减一后的非负整数层精确等价，L≥d 时得 N_L≥2^(L−d) binom(L−1,d−1)；固定正维 d，L≥2d 有显式正双边常数 ×2^L(L+1)^(d−1)，证明原比较阶；合并权重的真实有限和及 d=2,L=1 采样零坐标点权重确为零。 复用已验真实差层不交并计数与精确组合层数，正层坐标平移，真实 Mathlib 二项阶乘上下界给完整显式渐近；采样点总数与合并实际非零权重支持区分。
- 177–181 exercise h-7aafecbb44d979f2: 完整配答：真实差层唯一覆盖、不交张量和 h_l，N_L 的精确式、严格上界、正层精确计数与下界，以及二维逐层新增1,2,5,12和累积 N0=1,N1=3,N2=8,N3=20。 二维基于实际层有限集合与坐标0到n的显式双射及实际 rHn 乘积计数，内核求和计算而非未经证明的数值硬编码；此前真实 grid 证明完全复用。
