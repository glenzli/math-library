# Approximation theory — Ch.62 analytic interpolation exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Four exact source-object groups including two paired exercises (62.1–62.2 and 62.5 exercise 1–2 only). Actual Cauchy remainder, coefficient and positive infinite-product bound, full arbitrary prefix convergence, exact numerical bound. Ch.62.3–62.4 and exercises 3–5 are outside this batch and not counted. Frozen Ch.61 dependency reused. No shared entry change.

- 5–22 theorem h-55161f32c1c888dd: 真实 Lagrange 插值及圆周积分余项，任意 n≥1，所有单位圆盘点，闭半径 R>1 圆盘上的复可微函数。 实际 Mathlib Lagrange 多项式与唯一性和次数条件。节点多项式真实除式，精确部分分式恒等式，再将各简单极点项用 Mathlib Cauchy 公式逐项积分，给出原式且包含节点情形。
- 24–43 theorem h-f255f4f61737108a: 真实紧圆盘误差最大值、精确前缀 2^{popcount} R^{-n} 界、线性放大因子界、完整二进块因子2以及任意更小 R′ 的纯几何率和一致收敛。 真实外圆函数模最大值及圆盘余项极值；前章正无穷积和精确最大模结合反三角，实际围道长度界以 Mathlib 规范化积分估计；对 R′/R 的几何项收敛得全自然数统一常数。
- 103–107 exercise h-d156f1bc6817e505: 实际余项被积函数精确分解为 z 处和各节点的简单极点项；原节点处的留数系数与 −f(e_j)ℓ_j(z) 一致，插值节点处左右两边都为零。 已在主定理中显式使用简单极点之和及 Cauchy 公式线性积分（等同此处有限简单极点的留数论证，未假定一般留数结论）；基函数真实导数分母非零。逐项极点系数恒等并核验节点处积分被积函数恒零。
- 109–113 exercise h-cdcd3845b8d68582: R=2,M₂≤1 推出任意前缀误差≤16·2^{popcount}·2^{-n}≤16(n+1)·2^{-n}，完整 n=16 精确上界1/2048。 使用前章严格 C₂≥1/8 以及本章真实误差界；完整二进块保留2因子，真实有理数常量计算。
