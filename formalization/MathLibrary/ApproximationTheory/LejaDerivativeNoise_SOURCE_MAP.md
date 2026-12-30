# Approximation theory — Ch.64 noisy derivative exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Three exact source groups including two paired exercises3–4 (64.3 only); actual noisy Lagrange interpolation and fixed-order derivative bounds, true arbitrary polynomial norm growth, actual C₂ constant, numerical n=8 error. 64.1–2/ex1–2 frozen and not counted again; §64.4/ex5 outside this batch and not counted. No shared entry change.

- 62–85 theorem h-a519b0311e6266fc: 真实带噪 Lagrange 插值差的次数、全盘 supremum、实际任意阶导数误差及精确几何项加噪声项；完整块与任意前缀稳定性界。 真实迭代导数与多项式迭代形式导数一致，j≥n 恒为零。有限节点扰动差严格等于插值数据 η 的多项式。复用真实 pNoise, pLambda, pNoise norm 和一般前缀界，配答3证明 Cauchy 高阶界和完整噪声误差，完整块 pLambda 与 bLambda 定义相同，应用已验收 b_log_upper。
- 125–129 exercise h-0ed4e3603bca9512: 实际任意次数≤n−1 多项式在单位盘上 j 阶导数 supremum ≤ e j! n^j||P||，并严格控制真实节点噪声扰动和总导数误差。 倒置多项式既有真实增长界及 e 上界；半径 1/n 小圆满足扩大圆盘约束，Mathlib 实际 Cauchy 高阶估计，取 sup。用 Lagrange 真次数及线性差、实际 iteratedDeriv 差，再三角不等式叠加已验收解析几何项。
- 131–135 exercise h-aff5c6f299c263c4: 实际 C₂≥1/6，A(3/2,2)≤72，单位圆盘二阶导数精确误差界576(3/4)^n；n=8 时总噪声误差≤576(3/4)^8+128e ε(3+log8)。 真实无穷积的有限乘积不等式，2^k≥2k 尾项受公比1/4的级数控制，1/2+1/4+1/12=5/6；实际 HasProd 极限得 C₂≥1/6。代入真实 dConst、j=2 的 Cauchy 因子及 m=3 完整二进块对数 Lebesgue 界。
