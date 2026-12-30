# Approximation theory — Ch.67 noise and reconstruction exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: §67.4 and paired exercise5. Actual finite noisy samples and data-only recovery, exact true/alias/noise decomposition and independently bounded terms, actual narrow closed-strip supremum, exact symmetric finite geometric weights and bound tradeoff. Uses frozen §67.1–3. No other objects counted. No shared entry change.

- 84–103 theorem h-5b1d697398a037d2: 真实有限带噪数据 y_j=f(x_j)+η_j，实际双边离散系数及截断重构 P_K，任意允许噪声 2K<N 下的真实闭窄带一致三项误差；噪声实轴确为 (2K+1)δ，上方窄带精确有限几何和，截断上界下降与混叠/噪声界增大。 实际恢复只读取 N 个数据，复用已有完整 Fourier 级数/真双边混叠。全文真实闭带 supremum，精确正负频率有限和。单调性针对已推导的各项保证，而非额外声称实际误差总范数必单调。
- 131–135 exercise h-6e509af63176caea: 实际带噪系数差、每点噪声绝对值≤δ，真实傅里叶余项、保留频率混叠和噪声有限和三项精确分解；每项分别严格估计并相加得到全文统一误差上界。 真实闭带绝对 Fourier 和拆除有限 cut，对尾项严格重索引为 |k|>K；复用解析衰减和别名定量式，复指数窄带模界、逐点三角不等式、真实有限求和，无额外噪声统计假设。
