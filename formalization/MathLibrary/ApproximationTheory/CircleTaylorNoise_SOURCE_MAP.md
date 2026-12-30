# Approximation theory — Ch.65 coefficient noise source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: 65.2 and exercise2 only. Actual deterministic noisy DFT estimator, worst-case exact bound and attaining perturbation, off-mode zero, independence of N, radius growth and true combined alias error. Frozen 65.1/Ex1 are reused without additional count. §65.3–4/ex3–5 outside this batch, not counted. No shared entry change.

- 38–55 theorem h-0ff8945f9e0afed1: 实际带噪圆周 DFT 估计与精确无噪数据之差；确定性逐点复噪声单系数最坏 supremum 精确等于 εr⁻ᵏ，与 N 无关；加上真实混叠误差所得总界、r<1 严格增长（ε>0）和目标半径比。 对真实 uEstimate 作加法线性分解；实际 primitive root 模为1和有限和三角不等式，由配答2得到精确噪声界及达到界的相位噪声。实际 supremum 有显式可达上界，N 不影响它；固定采样半径小于1时正噪声随阶数严格增长。对 z 的真实 k 次项使用 (s/r)^k，真实总系数误差由已验收混叠和噪声三角相加。
- 109–113 exercise h-f53c99e81adbf12d: 实际混叠界（复用65.1实际 Cauchy 高阶系数尾界）和独立噪声界；针对 k 的真实相位噪声 εω^{jk} 逐点满足 ε 界且差恰为 ε/r^k。另证明其他不同低频 l<N 精确为零。 真实 uRoot 任意 j,k 幂范数为1、逐点三角不等式给噪声界；实际达到界的每项相消为同相实常数 ε，求和及归一化得到精确复数差。对不同模 N 的低阶系数复用实际 orth 得零，故不能假定同一扰动同时达到别的系数幅值。配答的混叠部分直接复用源已验收 u_alias_error，并在配对主定理陈述全部数学结论。
