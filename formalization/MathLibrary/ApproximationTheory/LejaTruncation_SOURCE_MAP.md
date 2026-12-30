# Approximation theory — Ch.64 noise truncation exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact source groups: 64.4 and paired exercise5 only. Exact ceil cutoff, least dyadic block, true noisy derivative supremum and uniform upper/error BigO rates; actual right-hand filter limits. No lower-bound claim. Frozen 64.1–3 and ex1–4 not counted again. No shared entry change.

- 87–109 theorem h-8f9e3e4c7602553b: 真实 n=ceil(log ε⁻¹/log q⁻¹) 与最小完整二进块 M，显式规模、几何项界及两种真实带噪插值误差统一上界和右极限。 正 ε<e⁻¹ 给 L>1，0<q<1 给 c>0。精确 ceil、最小块、幂单调性及日志增长，n,M 的 O(L)；使用真实 n 前缀/完整 M 块的 Λ 界得到任意 η 的统一常数，真实 Cauchy 导数总误差给两阶上界。配答5以真实 Filter IsBigO 及右极限验收。仅上界，不声称最优或下界。
- 137–141 exercise h-d7376d92c99fc643: 真实两个误差阶 εL^{j+1}(1+log L)、εL^j(1+log L) 的 IsBigO（ε→0⁺）及两者 Tendsto 0。 任意 n≤UL 的真实 Lebesgue 常数用 n(4e+2+2log(2n))，完整二进块用3+log M，明确乘积的 L 次数及统一常数。真实 vNoisyErr 非负；L→∞、ε=e^{-L}、1+log L≤L，由标准幂乘负指数趋零及夹逼，实际噪声随 ε 变化仍有两种 IsBigO 和收敛。没有引入反向不等式、最坏情形函数构造或最优性结论。
