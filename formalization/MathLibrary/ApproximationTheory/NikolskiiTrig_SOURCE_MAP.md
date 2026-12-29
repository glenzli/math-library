# Approximation theory — Ch.53 exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Nine verified exact source-object groups including five paired exercises. Genuine Haar circle probability, exact Riesz differentiation formula, trigonometric Nikol’skii inequalities and sharpness, Fejér norm bounds and exact Parseval equality characterization. Frozen local dependencies reused; no shared-entry change.

- 5–15 theorem h-537dba58431acad8: 真实圆周归一概率测度与任意有限复三角多项式的 Lp 范数，p≤q 的正向比较，精确 Bernstein 导数上界 n 及真实复系数。 定义有限 Fourier 和、实际 Haar 概率积分及实幂范数，凹幂 Jensen 比较；另独立证明真实 Riesz 2n 交错节点微分公式和权重绝对值总和 n，得到精确导数界而非较弱 e·n。
- 17–39 theorem h-4f4b1993209df166: 真实最大绝对值及半径 1/(2n) 的大值圆弧，积分质量下界、精确 Nikol’skii 常数和一般 p≤q 有限指数，零次与常函数边界。 真实连续映射在紧圆周取最大，精确 Bernstein 导数界给实参数增量界，平移周期积分与实际弧长，下界之后使用实幂和插值得出次数指数。
- 41–72 theorem h-7d398f3c220ceecb: 真实归一化 Fejér 核（次数 m−1、正性、峰值、三角比式）与近峰及远端逐点界，真实积分上下界及任意固定 p 的范数量级，有限与无穷 q 的次数指数不可降低。 复有限指数和配对与已验 JacksonS 几何界，正弦基本界控制近远；平移周期积分、显式幂原函数给上下界，取幂和实际范数比，利用实正幂沿 m→∞ 发散反证更低指数。
- 74–84 theorem h-73945ab517973197: 真实归一化 Parseval 与有限 Cauchy–Schwarz，L²→L∞ 精确常数 √(2n+1)、完整 Dirichlet 核达到等号。 Mathlib 实际 Fourier 正交基 Parseval，真实系数有限支撑，有限 Cauchy–Schwarz；常系数直接计算范数、零点及统一上界、锐常数的最小性。
- 88–92 exercise h-6da7c1b6d4426232: 用实际相位旋转 λ=conj(z)/|z| 保持模长并将复导数变为正实数，实际实部仍是同阶三角多项式、精确 Bernstein 界。 构造对称共轭系数表示实部、真实导数的线性映射复→实→复，单位相位保证统一范数不增，真实精确 Bernstein 应用于实值投影。
- 94–98 exercise h-cb989931aac312a4: 归一化 L¹→L² 常数 2√(πn)，非归一化 dt 范数常数 √(2n)，精确次数指数。 大值圆弧下界与逐点 L²≤M L¹，取平方根；明确 Haar/非归一化 Lebesgue 圆周测度转换及范数缩放。
- 100–104 exercise h-acf56ffd899e46db: 真实 Fejér Fourier 三角系数：范围内 (m−|k|)/m²，外部零；L¹范数恰 1/m。 实际 Fourier 有限和及正交系数，已证明的有限几何和平方结构导出对应展式，Mathlib 正交性/归一积分给零频及实际 L¹。
- 106–110 exercise h-fce753a2638dbcd6: 真实 Fejér L⁴/L² 范数比下界 √3(2/π)²/(2π^{1/4})·m^{1/4}，次数指数 1/4 不可降低。 一般上下界按 p=2、q=4 特化，准确常数化简，利用一般次数锐性得到指数不能降低。
- 112–116 exercise h-0644a2d6ea325a3c: 非零三角多项式 L²→L∞ 精确等号判定：存在非零复 a 与平移 t₀，使 c_k=a e^{−ikt₀}。 实际取最大点，旋转各系数至峰值后有限复平方差方差为零，故每个系数等于同一平均值；反向实际范数与峰值相等。
