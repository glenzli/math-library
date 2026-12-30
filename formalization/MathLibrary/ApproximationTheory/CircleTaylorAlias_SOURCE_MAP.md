# Approximation theory — Ch.65 exact circle sampling source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: 65.1 and exercise1. True Cauchy–Taylor coefficients, actual uniform convergence, unit-root DFT and exact infinite alias sum, arbitrary polynomial exact recovery and geometric bound. §65.2–4/ex2–5 outside this batch, not counted. No previous source module imports and no shared entry change.

- 5–36 theorem h-cd84524530eaeae5: 真实任意完整均匀圆周采样的 Cauchy–Taylor 系数及精确混叠恒等，实际解析函数系数混叠误差 MR⁻ᵏ(r/R)ᴺ/(1−(r/R)ᴺ)，固定 k 的几何衰减。 实际已固定 Mathlib cauchyPowerSeries，闭圆盘全纯的原假设推出真实 Taylor HasSum、factorial 迭代导数桥与高阶 Cauchy 界。在内盘绝对统一可和的控制几何级数得到 HasSumUniformlyOn。配答1严格推导实际单位根正交及有限求和与级数交换；对真正混叠尾项用实际 Cauchy 系数界控制，几何级数精确求和、真实 atTop 误差趋零。
- 103–107 exercise h-d507479573a987ce: 真实单位根正交、模 N 同余项的精确级数混叠式；对次数<N的任意真实复多项式精确恢复每个系数。 单位根取实际 Complex.exp(2πi/N)，Mathlib primitive root 及有限几何和证明 orth。对任意真实 HasSum 节点数据交换有限和与级数，精确用 Nat.divModEquiv 将同余项改写为 qN+k，恢复实际带半径除数的混叠式。多项式有限支持 HasSum 后，q>0的系数均严格为零。
