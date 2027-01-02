# Approximation Theory — Ch82.1 exact real Fourier periodic kernel and uniform convergence

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Source L7–14, anchor h-f0295d7c521b76f5.

Ch82.1 L7–14 真实一维加权 Fourier 周期核、精确实余弦展开及真实绝对一致收敛。 原文 L7–14（式10–11 及首句收敛声明）：用上一章真实加权逆 Fourier 权重 r_j(k)=lWeightedInvFactor 建立真实复指数 e^{2π i kx}，其模恒为1且实 x 的周期为1。定义真实 ℤ 索引核和与正整数（自然下标 n+1）余弦级数；对每个 k 与 x，实际复 Fourier 项的模恰为 r_j(k)。利用前章已验收 s_j>1/2、γ_j>0 时真实逆权重总和的 Summable 证明核级数绝对可和；使用 Mathlib 实际 TendstoUniformly 对任意实 x、Finset ℤ 上 atTop 的真实有限和证明绝对统一控制和一致收敛（不使用代理函数）。通过实际正负整数项配对、真实复 Euler 公式和正负频率权重相等，精确得到 1+2γ_j ∑_{k≥1} k^{-2s_j}cos(2πkx)，余弦级数也真实绝对可和，复核为这一实值且虚部零，并严格证明周期为1。不声称 L16–19 的多维离散格点平均恒等式、L21–32 增量或任何 FFT 成本；这些将作为后续独立原文对象。
