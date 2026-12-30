# Approximation theory — Ch.67 periodic analytic strip exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: §67.1, paired exercise1. Actual continuous closed strip, holomorphic open strip, rectangle Cauchy shift and exact periodic cancellation, full horizontal Fourier series with uniform M-test, actual double-sided geometric tail. Uses direct horizontal Fourier uniqueness rather than identity theorem (same conclusion, no asserted expansion). No other objects counted. No shared entry change.

- 5–32 theorem h-b837c14a3cedb41f: 真实闭解析周期带的 Fourier 系数 c_k 精确水平线位移，|c_k|≤M exp(−a|k|)，全窄闭带绝对一致 Fourier 级数确实恢复 f，截断误差≤2M exp(−(a−b)(K+1))/(1−exp(−(a−b)))。 实际复矩形 Cauchy-Goursat 及竖边严格周期消去，闭带连续性允许直接取 y=±a；真实 AddCircle 连续 Fourier 定理应用于每条水平线（该证明用直接 Fourier 唯一性，与原文恒等定理等价），严格系数桥、真实几何级数整数双边尾项、全窄带一致收敛和真实矩形 supremum。
- 107–111 exercise h-467c2ba3775bde5f: 实际矩形位移与指数系数衰减复用主定理；用真实水平 Fourier 变换、绝对 M-test、正负整数几何尾项精确求和推导窄闭带截断上界。 每条水平线的连续周期延拓及 AddCircle FourierCoeff 精确对应，真实系数按 exp(−ky) 加权，证明逐点和一致恢复；绝对收敛指数尾通过双边整数几何级数，非假设 Fourier 展开。
