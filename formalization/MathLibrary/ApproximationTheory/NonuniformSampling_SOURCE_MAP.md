# Approximation theory — Ch.41 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Ten source objects including all five paired exercise answers. Actual AC complex one-end sharp Poincare by Riccati identity and limit, nonuniform cyclic grid, measurable sample reconstruction and weights, global maximal gap energy and norm inequalities, sharp failure threshold, node uniqueness by polynomial roots, exact discrete Parseval, unstable three-node examples, six-node shifted grid and aliasing. Exact source/solution spans and declarations in JSONL.

- 7–16 theorem h-a12d23a8b5c03e5e: 任意真实复值绝对连续函数 u，闭区间 [a,b] 的真实 a.e. 导数平方可积且一个端点归零，平方积分≤(2(b−a)/π)^2 倍导数平方积分。 实际 Mathlib AbsolutelyContinuousOnInterval 和 intervalIntegrable，而非仅光滑或假定不等式。采用不同但完整的无奇点 Riccati 平方证明：取 0≤L<π/(2(b−a))，构造 L tan(L(b−t))（另一端点对应 −L tan(L(t−a))），在全闭区间验证真实导数 v′=−L²−v² 和 AC 性；由真实 AC 乘积 FTC、端点值及非负积分得到 L²∫u²≤∫(u′)²，严格单侧极限到锐常数。复部实部由 AC 定义投影，a.e. 实虚导数构成真实复导数，平方能量相加。原文达到等号的实际正弦计算在41.1配对习题。
- 20–31 theorem h-183664c8617be24d: 实际一圈严格递增的 M≥2 节点、正间隔、最大空隙、两邻半格采样常函数及正权重 w=(前间隔+后间隔)/(4π)，权重和1及真实连续积分能量=带权样本能量。 实际结构 SGrid 包含全圈递增与端点周期，明确左/右半闭格子，真实有限指示函数和在每个半格取样值，证明有界可测、L² 可积；精确相邻间隔求和、环状权重换位与周期端点值；将原始 Lebesgue 区间积分切分为有限半格再合并，归一化后给原式。
- 33–47 theorem h-20bac04fbb7aeb6d: 实际 AC 周期 g、L² 导数的最大空隙采样误差≤Δ/π·‖g′‖₂，所有真实次数 n 三角多项式的带权采样范数同时满足 (1−nΔ/π)‖p‖₂ 和 (1+nΔ/π)‖p‖₂ 界，严格小间隔保证单射。 逐个真实半格对 g 减去实际对应端点样本，AC 保持和导数不变，精确调用两端任一版本锐 Poincaré，半格长度≤Δ/2，通过真实有限相邻区间积分求和及平方根。借真正 Lp/Hilbert 范数与归一化积分一致、逆三角不等式连接样本范数。实际 Fourier 有限频带及 Parseval 得导数能量≤n²·p能量；严格正下界与非零有限 Fourier 能量证明单射。
- 51–51 theorem h-1f798e1ab7e1fdef: 对每个 n≥1，确有 M=2n 等距样本、最大空隙恰 π/n，而真非零 sin(nθ) 的所有样本为零。 实际均匀节点结构的间隔、严格等于阈值，复用冻结正弦模式的范数一、次数 n，样本位置的真实 sin(jπ)=0。严格否定无条件 Δ≤π/n 的正下界保证。
- 53–53 theorem h-4de048c9e33e793b: 任意一圈不同的 M≥2n+1 节点，对 n 次三角多项式的样本映射必单射，不要求最大空隙。 采用冻结真实 Laurent 清分母多项式 dDisk，准确验证 natDegree≤2n，节点在一圈内严格不同，证明指数映射在该实区间节点上单射；若全样本为零，实际多项式有 M 不同根，Mathlib 根数上界迫使零多项式，指数非零再推出原 f 恒零。三点样本退化是本章独立习题。
- 57–61 exercise h-a4fe7891c9d920a7: 真实 u(t)=sin(πt/(2h)) 的平方积分 h/2、导数平方积分 (π/(2h))²h/2，原锐系数不能缩小。 实际光滑正弦实导数和真实 Lebesgue 区间积分，仿射换元到 [0,π/2]，Mathlib 正弦及余弦平方积分原式；从两条精确等式推导任何适用常数≥(2h/π)²。
- 63–67 exercise h-a6661bec8e575f4e: 真实 M>2n 等距节点中 w=1/M，最大空隙上下因子恰 1−2n/M 和 1+2n/M；实际离散采样能量恰为全部 Fourier 系数模平方和，等于连续能量。 实际单位根 z^M=1、非零带内差频满足 z≠1，几何和精确消去；真实有限 Fourier 和与共轭乘积双重展开，重排有限三重和，仅保留 k=l 对角，正交样本平均精确相等；用真实连续 Parseval 确认等式。
- 69–73 exercise h-67148d9aae93ceaf: 真实节点 0,π,π+η，0<η<π，对次数1必单射，但 sin θ 样本能量 sin²η/4，真实连续能量1/2；η→0+ 无统一正下界。 构造实际三节点正间隔网格、用已有节点单射定理，第三点权重1/4且样本值−sinη，前两点值零；真实区间正弦平方积分为1/2。给任意 C>0 显式 η=min(π/2,√C/2) 使样本能量<C倍连续能量，并验证比率 sin²η/2 的实际右极限0。
- 75–79 exercise h-159d54391cb11db4: 实际六节点仅将第1点右移 π/12，前两间隔5π/12和π/4、其余π/3，六个精确权重(3/16,1/6,7/48,1/6,1/6,1/6)，最大空隙5π/12，n=2 的界因子1/6和11/6。 真实六节点网格严格顺序，逐个有限下标验证间隔和权重，求真实最大值并代入 n=2；一般归一化已验证权重和一。
- 81–85 exercise h-9abeb1e01e1a56c8: 真实 M≥2 等距点的 g=e^{iMθ} 在所有样本等于1，实际周期分段常数 Sg≡1，归一化误差范数√2、导数范数 M，原界右侧恰为2。 所有节点复指数等于1，真实完整半格覆盖及圆周提升使周期 Sg≡1。实际 L² 误差等同 Fourier M−常数1，利用系数正交与 Parseval 得模平方和2；真实单频导数公式和恒模积分给导数范数 M，最大间隔2π/M 得原误差界右端2。故增密同时增频并非固定函数收敛例。

Reuses frozen DyadicInverse, HigherJackson, JacksonModulus, Alternation, BestPolynomial; no shared-entry change.
