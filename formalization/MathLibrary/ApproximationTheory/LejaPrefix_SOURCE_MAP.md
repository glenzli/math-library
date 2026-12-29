# Approximation theory — Ch.63 general prefix stability exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Four exact source-object groups including exercises 4–5 (63.3–63.4 only). Actual reverse polynomial/exterior growth, exact standard Cauchy derivative and convex-domain mean-value theorem, near-node Lagrange bound, actual arbitrary-prefix angular bucket sum, minimal dyadic block, explicit and IsBigO asymptotic Lebesgue bound, true perturbation maximum and thirteen-node worked example. Frozen 61/62/63.1–2 dependencies preserved. No shared entry change.

- 68–92 theorem h-3ca66e6317a50f2f: 真实任意多项式的倒置多项式及外部圆幂界；圆盘内一阶导数 en·||P||_D；实际前缀 Lagrange 近点与远点组合上界。 实际系数有限和倒置多项式在非零点精确等于 z^n P(1/z)，真实连续紧集最大值及最大模原理给外部增长。真实半径1/n围道 Cauchy 一阶导数界；配答4以凸圆盘差商及冻结补多项式界给实际基函数近点上界，含节点处。
- 94–109 theorem h-6ad2137c6b8a9e5f: 真实任意前缀 Lebesgue 极值，Λ_n≤4en+N(1+log N)≤n(4e+2+2log(2n))，n=1值1，以及真实 O(n log n) 和扰动 supremum 界。 真实有限节点数据 Lagrange 多项式及差分、连续紧圆盘和单位圆 Lebesgue 极值。实际最小二幂通过 Nat.clog 严格证明满足 n≤N<2n（n≥2），具体对数界以及实际 Filter.IsBigO 结论；真实噪声最大范数≤εΛ。
- 131–135 exercise h-ff3389b551c1b3f1: 真实 ||P′||_D≤en||P||_D，实际单位圆盘内前缀节点差商及 Lagrange 近点上界2en。 真实倒置多项式和外部增长由主定理实现；实际半径1/n Cauchy 导数估计，(1+1/n)^n≤e 的精确指数证明，凸闭单位圆盘的实际复导数均值不等式，冻结导数逆与联合最大模≤2；节点自身使用真实 Lagrange 基值1。
- 137–141 exercise h-d1449938cb27924e: 真实圆周/圆盘 Lebesgue 极值、任意前缀角距桶≤2、每桶贡献及调和和上界，n=13 任意数据扰动实际最大模≤ε(52e+16(1+log16))。 独立单位模相位的真实插值多项式，以复最大模原理得边界极值。实际前缀角距桶是冻结完整单位根角距桶子集；第0桶近点界4en，非零桶 N/k，真实有限分桶求和及 harmonic 对数上界。实际 n=13,N=16，代入扰动 supremum 保留精确符号常量。
