# Approximation theory — Ch.74 actual two-dimensional weighted telescoping

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source61–76; no additional exercise claimed.

- 61–76 theorem h-cbbd57c769e35024: 任意实数a>1及L≥0的真实二维权重(1,a)，逐第二方向层j=0至floor(L/a)，第一方向层i的真实索引恰截至floor(L−aj)，第一方向差值实际望远镜；真实张量Q_i⊗Δ_j为公共矩形上的实际归一Q权重乘有符号差值权重，规则同时等于两种原文组合展开。 使用实际uIndex成本、Nat.floor不等式给出有限纤维双射，使用已验nD_expand、n_weights_telescope和真实yQ公共矩形权重恒等式，完整证明61–76的两式；不计77起噪声与数值例。
