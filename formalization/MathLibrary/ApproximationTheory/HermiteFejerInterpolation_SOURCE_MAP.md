# Approximation theory — Ch.49 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Nine verified exact source-object groups including five paired exercises. Genuine Chebyshev-root Hermite–Fejér polynomial interpolation, positivity and linear operator norm, localization and uniform convergence, sharp angular-grid rate, Hölder and cusp bounds, and negative extrapolation example. Frozen Ch.10 node definitions depend on Ch.9 and Ch.2. No shared-entry change.

- 5–27 theorem h-2d9c4882bc83aeaf: 对任意正整数 N（代码 n+1）和真实 Chebyshev 根，存在唯一次数≤2N−1多项式满足输入值与节点导数为零。实际 Lagrange/Hermite–Fejér 多项式及权重公式、正性、和为1、凸包稳定性及真实连续线性算子范数=1。 用 Chebyshev 微分方程、节点导数正方精确值、实际多项式因子和两次导数求权重；两个插值解差被所有互素一次因子的平方乘积整除，次数强制相等。区间内公式非负、常数插值唯一性给权重和，实际算子取常函数1证明范数恰为1。
- 29–45 theorem h-948e10d702f3f50b: 真实权重二次距离和=T_N(x)^2/N，远距离权重质量≤1/(Nd²)；真实连续性模误差界及 H_Nf 在 C[-1,1] 中一致趋 f。 节点反射配对和为0，逐项多项式因子恒等式包括节点处。远集合用距离平方下界，连续数据按近远分割估计误差，紧区间均匀连续性给模变小，取 N 足够大。
- 47–64 theorem h-4a7832c79b69cbce: 真实角度 A,B 比值恒等与正弦下界，最近节点与远角度网格计数，给出一次绝对矩≤π²/(2N)+(2/N) Σ_{k=0}^{N−2}(k+1/2)⁻¹ 以及 Lipschitz 一致误差的 (1+log N)/N 精确常数界。 和差化积证明比值与 B>0；用角度格取最近节点，余弦 Lipschitz 与距离下界，分别控制最近项和其它项；双向格求和与调和和积分估计。评价点若为节点直接为零，不除零。
- 66–74 theorem h-93b159a2288d1a41: 真实偶数节点数 N 时，在0评价输入绝对值的插值等于 N⁻²Σ|x_j|⁻¹，且具 (1+log N)/N 正下界；奇数节点数时零本身为插值节点，误差=0。 偶数节点评价 Chebyshev 平方=1、无零节点，对称角度离π/2配对并精确计算真实插值，正弦上界给必要对数下界；奇数情形实际中间节点为零且插值满足数据。
- 78–82 exercise h-e26bc800807e71f9: 实际两个 Chebyshev 根 ±1/√2、平方=1/2，输入 t 的插值为 (3/2)X−X³；输入 t² 的插值为常数1/2。 两根的真实值与导数计算，构造候选多项式后用双节点条件及唯一性确定二者。
- 84–88 exercise h-4fe611338eb4cc8e: 真实两端 x=±1 的绝对距离加权和精确=1/N。 Chebyshev 端点平方=1，节点严格在区间内，真实权重公式每项化为 N⁻²，求和。
- 90–94 exercise h-11f3e1429a29c7cd: 任意0<β≤2，真实权重 β 次绝对距离和≤(T_N(x)²/N)^{β/2}；0<β≤1 Hölder 数据一致误差≤L N^{-β/2}。 非负权重和为1，真实非负实幂凹性及弦 Jensen，复用实际二次矩；逐项 Hölder 和 Chebyshev 范数界得一致界。
- 96–100 exercise h-c8fd30235d130fc7: 偶数 N=2m 的绝对值插值在0真实等于 (2/N²)Σ_{k=0}^{m−1}1/sin((k+1/2)π/N)，以两条正弦界、半整数调和和及对数尺度双侧估计。 对称节点求和精确配对，正弦上下界把和夹在半整数调和和之间，再用调和和积分比较联同正文定量界。
- 102–106 exercise h-58e642279e582d2f: 任意正 Chebyshev 节点，x>1/x_j 时其真实权重严格负；真实处处非负多项式输入存在，使其插值在此点取负。 由节点不超过1与 Chebyshev 外区间严格绝对值界得平方商正，权重一次因子负；选真实 Lagrange 多项式平方并用插值唯一性。
