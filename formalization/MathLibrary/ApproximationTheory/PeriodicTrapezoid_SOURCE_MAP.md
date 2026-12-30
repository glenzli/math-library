# Approximation theory — Ch.67 periodic trapezoid exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: §67.2 and paired exercise2. Exact integer unit roots and infinite aliasing after finite sum, genuine periodic trapezoid, geometric bound and entire complex and real-axis real cosine witnesses. Uses frozen §67.1 and Ch65 primitive root. No other objects counted. No shared entry change.

- 34–58 theorem h-d3cc61c09051ad23: 真实周期 N 点梯形平均、首尾折半等价、积分即 c0，整数单位根正交、双边精确 Q_N=∑ℓc_{ℓN}；实际误差≤2M exp(−aN)/(1−exp(−aN))。真实闭带有界的复指数与实轴实值 cos 函数达同一指数级。 复用已严格核验的周期解析带、实际 Fourier 展开和整数几何尾；真实循环群 zpow 正交、有限平均 HasSum 交换、整数倍数等价重索引及实际积分。源中的实余弦复带界和采样误差独立证明。
- 113–117 exercise h-9e61197af9361789: 精确网格单位根/混叠及误差界复用主定理；实际 f_N=M e^(−aN)e^(iNz) 是整个解析周期函数，闭带上界且达到 M，积分精确零、每点采样为 M e^(−aN)、误差精确 M e^(−aN)；固定 a,M>0 无统一 o(e^(−aN))。 实际四ier频率正交给积分零；具体可微函数与每点网格和，精确归一量；以实序列 Tendsto 的任意统一上界反证。
