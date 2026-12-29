# Approximation theory — Ch.52 exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Nine verified exact source-object groups including five paired exercises. Actual negative-binomial PMF, exact generating series, real weighted norm and operators, quantitative local bias and global weighted convergence; frozen Szász–Mirakjan dependency. No shared-entry change.

- 5–38 theorem h-117cd639f3c03e80: 真实 Baskakov 权与负二项 PMF、几何卷积、生成函数（收敛域内）、均值与中心二/四次矩、零点退化、仿射再现、局部一致及 C² Voronovskaya。 用 Mathlib 真实二项几何级数归一化负二项 PMF；实际下降阶乘移位与几何卷积得到矩，真实概率积分线性、近远分割与前章原 Taylor 余项，严格紧区间一致量词。
- 40–57 theorem h-4bf155da8870b00c: 真实二次权重范数与两种实际概率算子；二次增长可积，紧区间统一可和级数保证连续；权重像精确式及范数上界。 定义真实上确界加权范数，利用前章 Poisson 与本章负二项的二次矩，真实概率积分正性和权重比较；对局部参数区间作几何/Poisson尾统一支配，实际连续性及有限加权范数。
- 59–76 theorem h-0fe355f880e750d3: 真实连续二次加权函数、无穷远比值有限的子空间上，两种实际概率算子加权范数强收敛。 先用有界函数的局部一致与无穷远分母趋大；分离 Lw，显式连续截断比值趋零部分，真实算子线性与权重像的矩差、统一算子范数控制剩余，严格 ε 与 Tendsto。
- 78–86 theorem h-1dd759ac23a8fbcc: 真实余弦输入，Baskakov 复生成式、远点 x_N=2πN 的分母极限 1−2πi、模大于1，值趋0、误差趋1，全半轴无权不一致；加权趋零。 真实生成函数在 e^{i/N} 代入取实部；利用已证中心化指数极限控制分母，再以几何衰减；实际误差和量词、余弦归一比值趋零与全局加权结论相容。
- 90–94 exercise h-96f14530f09ad353: 真实任意阶下降阶乘矩、采样二次和三次矩，准确首阶二次偏差。 收敛复生成式及真实阶乘移位系数，普通幂精确变换、实际积分与缩放，不使用不适用条件。
- 96–100 exercise h-56071cc16ce52e64: 真实矩生成函数前四阶的截断系数，几何对数系数的中心化使一阶消失；从四阶与二阶平方关系独立核验真实四次中心矩。 定义五系数的真实截断乘法与指数/负对数多项式，按 e^t−1 的四阶截断计算对数，实际期望矩系数与其指数相等；中心化乘以 exp(−Nxt) 与去掉对数一次项等价，再以24倍系数连接真实中心矩。
- 102–106 exercise h-25af94652ad1635c: 二次尺度 x(1+x)/(1+x²) 的真实最大值 (1+√2)/2（在1+√2处），正算子精确的加权算子范数。 用配平方证明全域上界并在实际最大点取等；真实范数为上确界而非任意界，权重函数范数为1并取等。
- 108–112 exercise h-a250726a6201162d: 两种实际概率算子的二次数据加权误差精确范数 wSharp/N，正 x 处不再现二次，随 N→∞ 加权误差趋零。 用真实二次矩及精确上确界与取等点计算，正方差保证非再现，倒数极限保证加权趋近。
- 114–118 exercise h-1e44a6fad6e70ef4: 真实余弦在两种概率算子下利用有界性与局部一致直接得加权范数趋零；远点同样加权误差趋零。 不用一般 Cw* 定理，用正性实际积分的有界性、近端局部一致与远处二次权重，严格直接 Tendsto。
