# Approximation theory — Ch.18 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Pinned Lean 4.29.1, Mathlib 5e932f97. Eleven source objects, five paired exercise answers; exact spans and declarations in JSONL.

- 7–13 definition h-7e0fdbbc7f4f94f5: 实际 ZMod N 网格角度和余弦节点、原函数采样及偶化观测；偶化不增加统一绝对噪声；实际 DFT 有限 Fejér 核卷积。 采样角 2πj.val/N，正负下标的余弦严格相同；实观测成对均值不放大误差。使用 Mathlib 实际 ZMod DFT 与标准加性特征，精确对应有限核。
- 15–25 proposition h-368d3ee5bfebc3c7: 任意 N≥m≥1 的单位根平均、离散 Fejér 非负归一质量及数据一致模收缩；实偶数据为实际次数≤m−1 的多项式。 所有整数频率精确单位根平均与真实有限权重，复数据也收缩；实偶 Fourier 系数为实且对称、输出 Chebyshev 有限和代数多项式。
- 29–56 theorem h-ced9d18295c5573d: 真实 de la Vallée Poussin 离散滤波组合及 Fourier 乘数、N≥m+n 再现全部次数至 n、统一噪声误差≤2m/(m−n)E_n+(m+n)/(m−n)ε；m=2n 时4E_n+3ε。 实际复 Fourier 全频率乘数，正负低次频带无混叠；真正的 Chebyshev 张成空间与最佳误差存在证明，任意偶化数据点误差，无概率独立假设；真实输出次数≤m−1。
- 58–58 remark h-7db21cf6bfbe2406: N 个等距角位置严格对应 floor(N/2)+1 个不同代数节点。 对 ZMod N 真实余弦节点按负下标对称，整数半网格覆盖；余弦在[0,π]严格递减保证唯一。
- 62–64 example h-f2492646c6b2b31f: n≥2,m=2n,N=3n−1 时实际 T_n 样本的 DFT 仅 ±n、±(2n−1) 各为1/2，滤波结果 T_n+(1/n)T_(2n−1)≠T_n。 实际余弦分解和模 N 同余分类、真实有限 Chebyshev 和权重；在 x=1 验证额外项严格非零。
- 66–77 proposition h-03700a75794b162b: 任意实际绝对可求和 Fourier 系数连续圆周函数，离散重建减连续滤波的一致误差≤2∑_{|k|≥N−m+1}|ĉ_k|，N≥2m−1 改为1；精确别名系数 ∑ℓ ĉ_(k+ℓN)。 Mathlib Fourier 一致求和的真实连续函数空间，通过实际采样 CLM 导出别名和，整数同余纤维等价重排；每个带外频率最多2或1次贡献，实际有限滤波系数和与一致范数；另证明与前章实函数滤波相同。
- 85–89 exercise h-1750d538701febba: n=2,m=4,N=6 对实际 1+x+2x² 精确输出2T_0+T_1+T_2，实际六个角仅4个余弦节点：1,1/2,−1/2,−1。 精确多项式次数、Chebyshev 代数展开和实际采样再现；四个节点角度与余弦值均精确计算。
- 91–95 exercise h-60b29f4cdcc7da14: N=5 时 T_2 输出频带 |k|≤3 的实际 DFT 在 ±2,±3 为1/2，其余0，滤波结果 T_2+(1/2)T_3。 精确退化配置是例题18.3 的 n=2 特例；真实系数及整个多项式输出，不仅数值。
- 97–101 exercise h-8706a389c40a97a2: 实际 T_N 恰次数 N，样本与常数1相同且函数不同；不存在确定性算法同时精确；也不存在对相同数据概率1分别输出二者的随机算法。 任意正 N 下精确余弦周期与点值区分；任意确定性函数、以及概率分布映射且单点可测时，两互斥单点质量均1违反总质量1。
- 103–107 exercise h-537aea99957adc1a: N≤30,m=2n 满足再现条件时最大 n=10 可达；E_10≤10⁻³、ε≤2×10⁻⁴ 的实际恢复误差≤0.0046，输出次数≤19。 精确整数约束和达到方案 N=30,m=20；实际任意函数、统一点噪声与真实最佳误差的定量结论。
- 109–113 exercise h-8cd25ae49a3911d8: 实际任意 Fourier 系数指数界 Cρ^−|k|（ρ>1）推出离散与连续滤波差≤4C/(ρ−1)ρ^−(N−m)；N≥2m−1 系数减半。 绝对可求和由几何级数导出，双侧截断等比和精确计算，与实际一般离散尾界组合。

Independent project-local module importing frozen ValleePoussin, Jackson, Alternation and BestPolynomial dependencies; no shared entry mutation.
