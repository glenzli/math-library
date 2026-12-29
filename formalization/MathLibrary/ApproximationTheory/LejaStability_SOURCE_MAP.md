# Approximation theory — Ch.62 completed-block stability exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Five exact source objects including the three paired exercises 3–5. Actual Lagrange basis identities and angular separation, finite signed-bucket cardinal proof, exact midpoint distance reindexing and true two-sided logarithmic Lebesgue estimates, actual noise interpolation maximum and exact phase attainment. Numerical 32-node bound uses certified rational log2 enclosure. Only complete dyadic blocks M≥2 are claimed for logarithmic estimates. Frozen Ch61 and Ch62.1–2 reused. No shared entry change.

- 45–74 theorem h-0743706ddb58bd0f: 真实完整二进块 M≥2 与实际 Lagrange 基函数，真实紧圆盘 Lebesgue 极值不超过2+H_{M/2}≤3+log M。 使用前章真实节点和单位根，有限基函数和的连续紧集极值；实际角距半开桶整数 floor，按符号分组每侧至多一项，分桶求和与标准 Harmonic 对数界；原基函数及圆周最大模论证在配答3中精确核验。
- 76–99 theorem h-f8dc9f9a4660a98e: 真实完整块 Lambda≥(4/π)奇数倒数和≥(2/π)H_{M/2}≥(2/π)log(M/2+1)；实际插值扰动范数≤εΛ≤ε(3+log M)，并可达。 中点为冻结真实旋转因子，配答4给出精确全部 M 个节点的奇数角双射；逐项下界和真实 harmonic 不等式。真实有限节点数据插值线性与差分、紧圆盘噪声 sup 界；独立复相位的达到性与数值例在配答5。
- 115–119 exercise h-464654e6e886d81f: 真实单位根插值基函数的有理公式和有限几何和，实际最短角距 d，圆周上模长≤min(1,π/(Md))，圆盘和圆周 Lebesgue 极值相等。 精确节点多项式与导数、几何和恒等式及节点处连续值；真实复数比值主辐角绝对值，弦长确等2sin(d/2)，正弦线性界。实际单位模共轭相位与对应多项式，最大模原理将任一点的绝对值和提升到圆周极值。
- 121–125 exercise h-47fb2405e02cd0e6: 真实角距分桶宽2π/M，同侧节点至多一项，完整块对数上界；中点奇数角距离每个恰两次，真实对数下界。 实际根与参考点复数比值的主辐角，若差小于一个桶宽，单位根指数周期迫使整数差为0；同符号每桶至多1，最后一桶也成立。中点实际旋转点，奇数正负角构造所有真实根，严格有限双射保证两次出现；精确正弦值和逐项求和得中点下界与奇数和、调和数链。
- 127–131 exercise h-fbff148a4469bd8a: M=32，独立复扰动幅度≤10⁻⁶，真实最大扰动模严格小于6.5·10⁻⁶，任意预算ε下可达到εΛ。 精确相位构造使各项非负实数，连续 Lebesgue 函数取得紧集最大值；实际扰动插值的真实最大范数达到εΛ。标准 log2 的理论有理误差界与 log32=5log2，严格数字估计，不使用浮点近似。
