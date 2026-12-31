# Approximation theory — Ch.73 true weighted node rate and full Exercise4

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source lines135–143, paired exercise4 lines165–169, full solution4093–4105.

- 135–143 theorem h-1f8a316a9672e6a7: 真实计划节点数 N_L=aN w L、真实固定带权规则的最坏误差上确界，在固定参数下对全部 M≥0,L≥2m 存在严格正双边常数，使误差与 M N_L^(−s)(1+log N_L)^((s+1)(m−1)) 同阶；m=1时无对数因子，全部指数相等时真实网格、规则和最坏误差精确退化到第72章。 真实单轴临界层提供 N≥2^L，复用已验 c_grid_asymptotic、g_worst_lower、q_bound 和通用 d_scaled_decay；真实 log/衰减的双边变换及系数类上确界，全部同等时索引、系数类、规则、网格、误差精确相等。仅固定规则的最坏误差，非全算法下界。
- 165–169 exercise h-ec8e3be09223ea2f: 完整配答4：实际临界模式/子集非零支持与预算、正负频率互斥和精确计数、实余弦系数及真实积分/同号求积、逐模式幅值及合计锐下界；实际最坏误差L阶、实际节点数双边阶、1+log N与1+L比较、衰减转换和最终按N计量的双边正数量阶。 直接使用已验 f_mode_complete、gCos 与真实 Fourier 系数恢复、g_worst_lower，加上前述真节点与最坏误差比较。完整原题165–169、原配答4093–4105所有结论，包括严格正固定参数常数；不声称一般算法最优。
