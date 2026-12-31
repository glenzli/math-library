# Approximation theory — Ch.75 actual cumulative coefficient generating function and finite formula

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source37–48; no paired exercise claimed.

- 37–48 theorem h-66ba1161beea8c5f: 实际累积多维权重kCoeff d t的真实形式生成函数CSeries，V^d的每一系数精确是总层n的全部实际张量归一权重和，累计和得到C_d=V^d/(1−X)=(1−X)^(d−1)/(1−X/2)^d；实际逆分母的正整数幂精确系数binom(n+d−1,d−1)2^(−n)，c_{d,0}=1；有限卷积c_{d,t}=Σ_{k≤min(t,d−1)}(−1)^k binom(d−1,k)binom(t−k+d−1,d−1)2^(−(t−k))。 实际kCoeff逐总层分组，Mathlib真实形式幂级数乘积系数的Finsupp抗对角和与实际Fin d指标有限双射，证明真实累计级数；使用归一V和可逆(1−X)/gDen精确相消，标准Mathlib逆幂组合系数和rescale、Polynomial系数给有限Cauchy积，超次数项为零严格截断。仅计37–48，不计后续界/可和性/Ex2。
