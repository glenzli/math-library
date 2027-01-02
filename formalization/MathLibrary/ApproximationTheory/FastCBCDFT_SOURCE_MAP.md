# Approximation Theory — Ch82.2 exact DFT inversion and cyclic correlation

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Source L51–63, anchor h-a985df80b1f0e6a6.

Ch82.2 L51–63 真实 DFT 正逆公式、有限循环相关对角化和实际复指数数组恒等式。 原文 L51–63 式54–55 与61：对任意正整数长度 L（不假设二次幂或素数），使用 Mathlib 实际 ZMod L 上复线性 DFT 等价与逆映射，并用标准加性特征的整数代表公式、真实 Fin L↔ZMod L 双射证明正/逆 DFT 精确等于原书的有限复指数和，逆变换在每个合法整数下标确实恢复真实数组值。将上一个已验收实际实数组循环相关 lCBCCyclicCorr 通过真实模加法/复数嵌入识别为 ZMod L 上的有限和 Σ_a V_a U_(a+b)；通过交换两个有限和及实际加法置换 u=a+b、加性特征乘法严格证明 DFT(C)_k=DFT(U)_k DFT(V)_(-k)，并证明负频率 canonical index 是真实整数模余数，得到原书有限数组形式。附真实实值数组共轭对称和两次正变换、逐点乘积、逆变换的数学重建恒等式作为后续支撑；不声称 L64 中 FFT/补零/折返算法、复杂度、机器实现或误差，且 L64 不作为本对象计数。
