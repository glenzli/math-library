# Approximation theory — Ch.68 fixed cutoff three-term upper bound exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: §68.4 first finite fixed cutoff bound (lines 71–98) and paired exercise3. True finite input continuous-output algorithm, exact given C_ab constants and actual worst-error inequality. Does NOT cover later selection/joint bound lines100–116, exercise4 or1/5. Frozen genuine minimax and previous actual three-term error reused. No shared entry change.

- 71–98 theorem h-509d0f37ccd1dd1c: 固定偶数 N=2m 与 0≤K<m 的真实带噪 Fourier 截断恢复误差 ≤ C_ab [M exp(−(a−b)(K+1))+δ exp(bK)]，完全对应给定三组成常数 C_ab。 仅此节固定截断上界71–98，不计随后参数选择/联合量级100–116。真实 Fin N 数据延拓仅访问 N 个值，连续目标输出算法、逐点和闭矩形 sup 及其真 worst/minimax 上界；复用前章三项实际误差。
- 132–136 exercise h-846dd3b63c295e4c: 严格从真实双边有限几何和推出 ∑_{|k|≤K}e^{c|k|}≤2 e^{cK}/(1−e^{−c})；N≥2(K+1) 的指数与分母控制，三项分别对应指定 C_ab 第一、第二、第三部分。 具体几何和公式与正分母、完整指数比较、明确三个实系数无替代界；保留全部非负 M,δ 和 0<b<a。最后把三个估计加总得到真实截断误差保证。
