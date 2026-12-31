# Approximation theory — Ch.73 anisotropic weighted error rate, exact geometric product, saturation and full Exercise2

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source lines63–82; exercise2 lines153–157 and complete answer4047–4073.

- 63–82 theorem h-6452ad7849bf7204: 真实各向异性误差尾部通过已验临界分组，用 T=L−a(v)、max(T,0)≤L 和严格正间隙 g_i=s_i−tw_i，得到精确剩余几何积 ∏_{i∈S}(1−2^(−g_i))⁻¹，显式正常数及实际 I−A_L^w 误差 ≤ C M (1+L)^(m−1)2^(−tL)。若某实际高平滑轴取w_i=s_i/t，该几何和非 Summable（不是将实数0⁻¹误作∞、也不是宣称真实求积误差发散）。 复用已验真实H(T)及实际补集、坐标重排，有限 smooth 指标函数空间用 Equiv 到Fin m，复用真实几何乘积可和，逐项主控、精确余隙指数拆分；单轴注入的全部单位项证明饱和发散。独立完成63–82，不重复计40–47/49–61。
- 153–157 exercise h-707980872746c814: 完整配答：任意实阈值H(T)上界及可和性来源、实际临界方向分组和式与真实带权规则误差、严格余隙的真实几何积与显式正常数、实际上界。 已验 k_threshold_bound、l_rest_total、l_weighted_error 与本模块余隙几何和精确组合，原题及整个4047–4073配答闭合，不把单项H界当作完整题。
