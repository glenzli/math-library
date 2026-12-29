# Approximation theory — Ch.26 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Nine source objects, all five paired exercise answers. Exact spans and declaration inventory in JSONL. Actual Legendre derivative roots, Lagrange polynomial basis, positive exact quadrature, Hermite interpolation existence/uniqueness, iterated Rolle for general C^{2n}, sharp signed quadrature error and affine general interval.

- 7–13 definition h-19bd14a6fbeb8d9e: 真实 Legendre 导数全部 n−1 个内部实根与端点构成 n+1 个互异有序节点，端点导数不为零；Q=(X²−1)P_n′，基数多项式和权重是原公式，求积为真实有限和。 复用冻结第25章真实 Legendre 多项式及导数根的严格结论；实际 Finset 有序索引、次数和端点微分值、精确 monic 除法及非节点有理式，与 Mathlib Lagrange 基经次数及节点值唯一性等同，不把有理函数伪装为多项式。
- 15–30 theorem h-69943408f64f18ff: 对任意 n≥1 和实际实多项式，Gauss–Lobatto 求积精确到 2n−1；真实次数 2n 的非零积分反例证阶数不能再高。每节点严格正权 w=2/(n(n+1)P_n(x_i)²)。 实际 Lagrange 插值、带余除法、真实区间积分分部积分及低次正交，n=1 边界另证；由第25章已验收 CD 核和真实递推整理为节点核公式，积分再生给精确权重，节点 Legendre 值非零。非负见证次数恰 2n、积分正、节点求积零。
- 32–32 remark h-123a93332ae1602f: 权重和恰为 2；对任意两个实函数输入各节点绝对误差至多 ε，求积误差至多 2ε。 正权与常数多项式精确性及三角不等式直接证明；同节点数 Gauss 规则的历史比较属于背景，不重复计数。
- 36–59 theorem h-d82264924b850f89: 任意 n≥1、任意真实闭区间 C^{2n} 实函数：若第 2n 阶导数非负，I≤Q；一般误差不超过 C_n∥f^{(2n)}∥∞，C_n=2(n+1)/(n(2n+1)L_n²(2n)!)，为最小常数。真实 Hermite 插补存在且唯一，任意非节点逐点 Lagrange 余项成立。 构造真实 Hermite 插值：全部节点普通插值加 Q 乘内部导数校正插值；以多项式除法及内部 n−1 个零点证唯一。W 为真实节点乘积首一 2n 次，在区间非正、节点值及内部导数零；真实有限有序相邻节点 Rolle 添零并保留内部重零，迭代于实际 ContDiffOn 的逐阶导数，得任意阶逐点余项而无需选择可测 ξ。积分夹逼、Legendre 加权范数精确值，真实幂函数导数及误差取等证最小性。
- 63–67 exercise h-d3541c806d11fb25: n=1 实际梯形公式 Q=f(−1)+f(1)，x² 真实带符号误差 −4/3。 准确节点及端点权重，实区间幂积分直接计算。
- 69–73 exercise h-656fc800dd3d07ff: n=2 实际 Simpson 公式 (f(−1)+4 f(0)+f(1))/3，x⁴ 带符号误差 −4/15 且一般误差界精确取等。 真实 P₂′=3x，实际节点及权重；幂积分和第4阶导数范数，代入精确常数验证取等。
- 75–79 exercise h-af0cd7925f661aea: n=3 四节点 −1,−1/√5,1/√5,1，权重 1/6,5/6,5/6,1/6。x⁴ 求积且积分 2/5；x⁶ 求积26/75，带符号误差 −32/525。 实际 P₃′ 的二次根方程、根确在区间、正平方根恒等式、节点权重及实积分逐项计算。
- 81–85 exercise h-4f750cfe51ee8975: 任意 n≥1，Q(x^{2n})−I(x^{2n}) 正好为 ∫(1−x²)(P_n′)²/(nL_n)²。 不借助 Hermite 余项；真实 monic W 与 x^{2n} 的最高项相消使差在精确阶内，W 的求积零，直接代入精确实积分。
- 87–91 exercise h-bd4da53a922cd998: 任意非退化区间 a<b，真实节点变为 (a+b)/2+s x_i，权重 s w_i，s=(b−a)/2，权重和 b−a；误差常数乘 s^{2n+1}、导数符号保持。 实际区间积分仿射换元，闭区间 ContDiffOn 复合，逐阶真实导数的仿射缩放 s^{2n}，固定导数范数界，求积缩放 s；符号结果亦搬运。

Independent module imports the exact frozen Ch.25 LegendreProjection. All mathematical coefficients/integrals actual; no shared entry mutation.
