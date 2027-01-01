# Approximation Theory — Ch81.1 weighted inverse Fourier product mass and absolute convergence

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Source L7–13, anchor h-1dea04c900bc9a57.

Ch81.1 L7–13 加权逆 Fourier 权重、真实乘积总和及平方系数范数的绝对 Fourier 收敛；原生真实 Fourier 系数回收。下一 L15–17 最坏误差公式另行证明。 对真实整数频率定义 r_j(0)=1、r_j(k)=γ_j |k|^{-2s_j}（k≠0），γ_j>0。逐坐标正性和零频率归一；按 r_j(k)=γ_j lFactorInv(s_j,k)+1_{k=0}(1-γ_j)，利用原已严格验收真实一维 ζ 总和，证明每坐标可和且总和恰1+2γ_jζ(2s_j)。原生真正有限维 Fourier 逆权重 W(h)=∏r_j(h_j) 正且 W(0)=1，真实可和及总和乘积公式。用原文平方范数 N=∑|c_h|²/W(h)，逐项 sqrt 分解和有限 Cauchy–Schwarz，再由有限分部和控制的可和判据得到绝对系数可和与精确 sqrt(N) sqrt(∑W) 上界。利用正 W 有界于其真实总和，得无权平方可和；原生连续函数 Fourier 级数绝对可和，利用已有真实 Hilbert Fourier 基与 HasSum 唯一证明实际 Fourier 系数回收。γ_j 不要求≤1。L13 尾句引出下一独立对象 L15–17 的确定性最坏误差等式，此处不声称该等式、CBC 或误差率已经证明；只覆盖本段逆权重、范数及绝对 Fourier 收敛。
