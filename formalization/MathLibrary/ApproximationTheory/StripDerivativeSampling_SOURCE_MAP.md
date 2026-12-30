# Approximation theory — Ch.69 finite sampling lower bound from actual sine derivatives

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source line99 and paired ex5. Reuses true pClass sine witness and arbitrary function-valued output minimax. Exact iterated derivative norm with explicit maximizing point, exact prior norm, identical even-grid data, exponential lower bound for noise including zero. Section74–97 not repeated. No shared entry change.

- 99–99 theorem h-eb3b8f6968be83a3: 实际 N=2m 偶数网格无噪数据下，对任意实轴 r 阶导数估计算法，最坏误差≥M m^r exp(−ma)，且精确正弦两点见证给出更强 M m^r/cosh(ma)，任意非负噪声仍成立。 复用真实任意算法 minimax 与精确正弦先验、惰性噪声零向量，观测数据逐点真同一；实际 iteratedDeriv 与下界，对所有 m>0,r≥0。仅99行独立下界，不重复74–97噪声量级。
- 127–131 exercise h-14f2b8ad5a8da1b4: g_m 的真 r 阶导数=缩放后的 sin(mx+rπ/2)，其真实实轴最大模 M m^r/cosh(ma) 由显式实点达到；实际先验闭带范数 M，双曲余弦≤exp(ma) 导出指数下界。 完整配答3777–3787，包括真实任意阶导数轮换、精确模与达到点、实际闭带类及范数、精确偶数网格相同数据和 minimax 下界由同模块给出。
