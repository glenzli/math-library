# Approximation theory — Ch.51 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Nine verified exact source-object groups including five paired exercises. Genuine Mathlib Poisson PMF and probability measure; Szász–Mirakjan expectation, actual factorial moments and integrability, local convergence and Hölder/Jensen, C² Voronovskaya local bias, cosine global counterexample and affine saturation. No shared-entry change.

- 5–22 theorem h-c58454e89fac771c: 真实正整数 N=n+1、非负 x 的 Szász–Mirakjan 算子为 Mathlib 实际参数 Nx 的 Poisson 概率期望，所有至多多项式增长的实数据绝对可积级数，零点退化、正线性、常数/一次再现，任意阶真实下降阶乘矩及二、四次距离矩。 使用实际 Mathlib Poisson PMF/测度及其概率质量归一化，计数测度 Dirac 分解与真实积分级数；下降阶乘因子和阶乘消去平移求和，统一正整数幂可积，再由普通幂展开给中心距离矩。实际复数生成函数由真实指数级数推得。
- 24–40 theorem h-532b28beb27caa5f: 对全半轴连续有界数据与任意非负 R，真实远尾概率≤x/(Nδ²)，紧区间连续模误差≤ω_{R+1}(δ)+2MR/(Nδ²)，任意固定紧区间一致收敛；全半轴 Lipschitz 数据误差≤L√(x/N)。 真实 Poisson 指示函数积分与二次矩给 Chebyshev 尾界，近远逐点分开比较并积分，紧区间一致连续性得到连续模缩小，再令 N→∞，Lipschitz 由实际 Jensen 型 Hölder 矩界得到。
- 42–64 theorem h-e3fdc7ba6238741e: 真实半轴 C² 数据（零处单侧导数），二阶导数有界且一致连续，至多二次增长；实际 Taylor 积分余项近处≤ω_{f″}(δ)/2、全局≤M，真实缩放误差余项界及任意有界评价区间的一致 Voronovskaya 极限 N(S_Nf−f)→xf″/2。 真实闭半轴 HasDerivWithinAt、沿线段 FTC 和分部积分构造积分 Taylor 余项；用实际全半轴连续模给近远余项界，经实际中心二、四次矩控制尾量、再由紧区间 x 上界与严格量词给统一极限。
- 66–74 theorem h-1d7b9b068de6286d: 真实余弦输入的 Poisson 复指数生成式；取评价点 2πN 时输入恒为1，算子值趋 e^{-π}，不可能全半轴一致收敛。 真实复指数级数生成函数，取 z=exp(i/N) 后取实部；实际三阶 Taylor 余项控制中心化复指数趋 −π，通过指数周期去掉整数倍2π的相位，得到余弦极限和不一致。
- 78–82 exercise h-dc12708861ab72ac: 真实二次及三次 Poisson 插值分别为 x²+x/N、x³+3x²/N+x/N²，首阶缩放偏差分别为 x、3x²（后者固定紧区间一致）。 利用真实下降阶乘矩展开二、三次幂，积分线性与采样缩放，显式公式直接确定缩放偏差及统一极限，不使用三次数据不满足的全局二阶导有界条件。
- 84–88 exercise h-2e8eb503f7eabc72: 真实 Poisson 参数 μ 的四次中心矩为3μ²+μ，采样点缩放后为3x²/N²+x/N³。 普通四次幂分解为真实下降阶乘，实际积分减均值展开、完全消去高次项；中心四次可积性与缩放精确。
- 90–94 exercise h-bcb1ff3191292818: 真实半轴 Hölder 条件0<β≤1给误差≤L(x/N)^{β/2}，固定 R 时一致趋零，而 x 与 N 同阶时此估计不趋零。 由真实 Hölder 条件得到多项式增长和概率上可积，真实 Jensen 对平方距离的凹幂估计，代入真实方差，再逐点比较评价位置。
- 96–100 exercise h-7e9b5822e84db0b1: 对于每个正整数 c，真实评价点 x_N=2πcN，误差绝对值趋1−e^{-πc}，全半轴一致误差真实下极限≥1。 复指数中心化及三阶 Taylor 余项已经对任意 c 完成，实际余弦输入为1及绝对值连续性；整体误差上确界存在且有界，逐个 c 控制序列下界并让 c→∞得到下极限的等价 ε 量词。
- 102–106 exercise h-f9554768f479af10: 若真实半轴 C² 数据对每个紧区间的缩放误差一致趋于0，则为仿射函数；反之仿射函数精确再现。 将已证真实首阶偏差在每个 x>0 与趋零条件比较推出二阶导数为0，闭区间 FTC 两次得到 f(t)=f′(0)t+f(0)，实际一次/常数再现给逆向。
