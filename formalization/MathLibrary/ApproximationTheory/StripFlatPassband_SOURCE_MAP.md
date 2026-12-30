# Approximation theory — Ch.69 discrete flat passband precise norm and complex reproduction

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. §69.2 independent first part lines26–44 and paired ex2. Reuses frozen real and complex Fejer/discrete DFT facts; actual complex V_K, exact combination, finite maximum data and true sup norm, degree and arbitrary complex trig polynomial reproduction. Does not claim derivative amplification at line46. No shared entry change.

- 26–44 theorem h-fe0cd7ed75d69126: 真实离散 Fejér 核与其采样算子；V_K=2σ_{2K}−σ_K，N≥2K 的数据最大模→连续一致模范数≤3；实际频率带至多2K−1，N≥3K 对所有复系数次数≤K 三角多项式精确恢复。 复用第18章精确非负质量和真实DFT，保留 ZMod N 的真实网格、二维复数据、真实连续圆周输出，非只复用实偶多项式。实际线性再现及实轴 Fourier 表达。仅26–44，不计46行导数增益。
- 109–113 exercise h-6f6a15c8a2bd43fd: 有限 Fejér 权重公式、非负归一离散质量、准确离散卷积，范数收缩；真实无混叠充足采样条件与平坦乘子恰为1，通过线性性把纯频率再现推广至任意复系数三角多项式。 配答3751–3755所有论证环节；真实函数一致模范数与2σ−σ 算子界由同模块已证明，任意复低频多项式的真实连续输出。
