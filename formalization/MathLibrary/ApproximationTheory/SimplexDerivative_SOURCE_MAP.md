# Approximation theory — Ch.58 exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Nine verified exact source-object groups including five paired exercises. Real barycentric polynomial derivative, mixed differences, actual Lebesgue cube, derivative concentration, joint-convexity counterexample and PSD quadratic preservation. Frozen local dependencies reused; no shared-entry change.

- 5–17 theorem h-6830593992428784: 真实一阶坐标导数的重标有限差分公式、边界无除坐标，坐标保单调。 实际 MvPolynomial pderiv 等于真实函数方向 fderiv；逐重心指数求导与系数重排（配对题），真实网格相邻节点、安全非负。
- 19–31 theorem h-63c783930925fce5: 任意方向列表（对应多指标）的真实高阶导数、固定步长下降阶乘、全部节点与坐标纯二阶符号。 实际迭代 pderiv 和 fderiv，按列表长度归纳、下降阶乘；重心剩余质量允许所有单位位移，特殊二阶非负。
- 33–56 theorem h-d3a82574882ac54c: 开邻域 C^r 的真实混合导数多重积分恒等式，下降阶乘比率→1，一致导数逼近。 真实 Lebesgue 有限立方体限制与 Fubini，逐坐标微积分基本定理，开邻域真正 fderiv 连续阶数；实际多项采样误差和固定系数趋近。
- 58–83 theorem h-c86fb76e9792901e: 真实联合凸绝对线性函数的二次 Bernstein 多项式不联合凸，Hessian 对角零和混合负。 实际六个权重节点计算（配对题），真实 fderiv 两次确认 Hessian，明确中点违反联合凸性。
- 87–91 exercise h-80a1ab9011a0ca9d: 重心指数多项式求导、增减索引双射，精确多项系数乘法恒等与边界合法。 实际 pderiv 有限积 Leibniz，零指数自然灭项、两个非零方向；阶乘积、指数减一重标及有限和双射，不除以重心坐标。
- 93–97 exercise h-a6c2ad55d5db6f2c: 二阶混合差分精确式（方向可重合）和四个节点真实在单纯形。 高阶公式长度二专门化，明确四值差，使用一般立方体位移安全界。
- 99–103 exercise h-2b4dd6017fb0c7c2: 实际 Z-x 三项分解、Euclidean 期望范数 n^{-1/2}+2r/n 及阈值均值误差。 Ch57冻结真实独立协方差与 Jensen，Euclidean范数三角、网格质量和位移；实际概率 Markov、真实 sMod/sNorm，积分平均同一误差。
- 105–109 exercise h-08061c0bcf24b8bb: 实际六节点精确多项式 x+y−2xy，端点与中点 3/8>1/4。 枚举真实多项计数集六元素，实际权及节点函数值求和，明确两点和中点的不等式。
- 111–115 exercise h-f6e92f101f5070aa: 任意真实对称PSD矩阵二次函数的 Bernstein 仍联合凸，二次系数缩放1−1/n。 按真实多项协方差逐项求期望，二次项与线性对角偏差精确化简；非负倍PSD和仿射项的联合凸中点/Jensen证明。
