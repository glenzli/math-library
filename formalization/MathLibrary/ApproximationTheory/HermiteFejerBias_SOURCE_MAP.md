# Approximation theory — Ch.50 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Nine verified exact source-object groups including five paired exercises. Genuine Chebyshev-root Hermite–Fejér polynomial interpolation, exact linear bias, real closed-interval smooth data, uniform angular midpoint bias, Fourier weak averaging and saturation, exact exercise formulas and third-derivative rate. Frozen Ch.49 with transitives Ch.10, Ch.9, Ch.2. No shared-entry change.

- 5–22 theorem h-fae02b74fadd323b: 真实 N=n+1 Chebyshev 节点 Hermite–Fejér 算子的一次数据精确误差 −T_N T_{N−1}/N，以及实际一次加权距离矩。 实际前阶 Chebyshev 节点评价、根导数乘积=N，构造次数≤2N−1真多项式并核对所有值与一阶导数，以冻结第49章的双节点唯一性给精确等式及非零一阶矩。
- 24–56 theorem h-b41c2228615b612e: 真正闭区间 C² 函数的一阶、二阶单侧导数及连续 Taylor 积分余项，非对角差商与对角值，精确缩放误差=−f′T_N T_{N−1}+T_N² 真实角度中点平均；实际积分 A_f 且余项一致趋零。 实际闭区间 HasDerivWithinAt 数据及微积分基本定理、分部积分得到 Taylor 余项；DCT 连续性、紧矩形一致连续性、等距角度网格真实分割积分与权重二次矩给统一余项趋零，保留真实振荡项。
- 58–74 theorem h-2e0b8a3a2e9c2512: 任意连续测试函数 w 的真实有符号误差积分乘 N，趋于 1/2∫w(A_f−xf′)。 利用真实 Chebyshev 角度公式，连续参数积分 A_f 与显式系数，换元 x=cos θ；实际区间 Fourier 变换和 Mathlib Riemann–Lebesgue 引理使正弦、余弦高频平均趋零，再由统一余项控制积分。
- 76–87 theorem h-d02fc1152bbc7c8e: C² 数据整体误差 O(1/N)；若真缩放误差在整个区间一致趋零，则函数在闭区间恒定，常函数精确再现。 在任意内角附近以真实角度格构造两相位序列并严格控制距离，结合统一余项与连续主项，两相位极限相减迫使内点导数为零；FTC 推至闭区间。真实算子常数再现与连续系数上界给 O(1/N)。
- 91–95 exercise h-0b8543f0040caf5d: 真实二次数据精确插值 x²−(2x/N)T_N T_{N−1}+T_N²/N；x=0 时偶数 N 为1/N、奇数为零。 直接代入实际余项恒为1，节点和为零，真实 Chebyshev 在零点评价的奇偶差异。
- 97–101 exercise h-260e4846c324b38e: 真实三次数据 Taylor 余项 t+2x，A_f=3x/2，N≥2 时角度中点平均已等于积分；端点缩放误差 −3x/2。 实多项式 Taylor 恒等式；实际角度余弦积分的一二阶矩，离散 sin 差望远镜与 Chebyshev 节点对称得到节点矩；端点真实 Chebyshev 乘积值。
- 103–107 exercise h-75acf695b98c9e49: 真实一次与二次数据缩放有符号误差积分的极限分别为0、1/3；一次误差为奇函数，每个 N 积分恰零。 构造实际光滑多项式数据并求连续余项及角度平均，应用真实弱极限，精确区间幂积分；Chebyshev 奇偶性与变量反射直接给一次有符号积分为零。
- 109–113 exercise h-a5dfbbe42bdc77f1: x=1/2 时一次数据缩放误差随 N 模3 为 −1/2、−1/2、1/4（N≡0,1,2），存在两种不同子序列极限且无单一极限。 真实一次误差角度表达，三步两余弦同时变号，模3精确值及无限子序列。
- 115–119 exercise h-91dd552dd02a9caf: C³ 数据的真实二、三阶导数范数 M₂,M₃ 给余项界 M₂/2、差分 M₃|t−u|/6，角度被积函数一致 Lipschitz 常数 M₂/2+M₃/3，缩放渐近余项绝对值≤该常数乘 π/(4N)。 真实导数界和中值定理、余项积分及权积分 1/2 和1/6，余弦 Lipschitz；真实角度中点格积分绝对距离=d²/4，逐格求和、T_N²≤1 给精确系数。
