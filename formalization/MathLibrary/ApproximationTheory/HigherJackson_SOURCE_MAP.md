# Approximation theory — Ch.39 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Eleven source objects including all five paired exercise answers. Genuine compact periodic continuous function space, forward differences, modulus, C^r iterated FTC, actual positive normalized kernel and moment, true Fourier-band-limited signed Jackson approximant, high-order best uniform approximation theorem all degrees including uniform-mean small-degree branch, exact harmonic asymptotics, root-of-unity dual sharp cosine best approximation. The analytic identity involving derivatives is rigorously scoped to C^r (sufficient regularity for repeated FTC). Exact source/answer spans and declarations in JSONL.

- 7–21 theorem h-54b4a8640708cd64: 真实 2π 加法圆上的连续函数、平移等距、算子幂高阶前向差分及二项展开、连续模上确界，其单调性和零点极限；C^r 周期函数精确迭代积分及导数一致范数界。 在实际 ContinuousMap(AddCircle(2π),ℂ) 的范数上建立平移线性自同态、差分算子幂和有限二项公式；差分步长连续及紧空间一致范数给出真正右极限。原文“导数存在时”需保障 FTC；正式采用 C^r 正则性，对任意正负步长通过实提升和逐次 FTC 得到精确带方向的 r 重积分；导数由平移周期不变性得到有界性，导数范数用真实上确界定义并推出 t^r 界。
- 23–40 theorem h-6f83ca85242edfdb: 对所有实步长 h、正 t 和 r≥1，高阶差分范数至多 (1+|h|/t)^r ω_r(f,t)。 实际几何算子求和与交换式，利用两因子交换的幂分解、平移等距和 q=ceil(|h|/t) 证明包含 h=0 的全量词严格原式。
- 46–57 theorem h-b754cab0083dc13c: 真实归一化非负三角核 K_{m,s}，正归一化、质量一、连续延拓、正弦比幂等于几何和平方之幂，频率次数至多 s(m−1)。 从真实有限复指数和推出正弦乘积，除法仅在分母非零时，零点按连续表达式；给出实际区间积分正规化，证明正性与质量一。展开双重有限频率和得到真实非负核的三角多项式表示，实际频率带乘积和幂的次数控制。
- 59–76 theorem h-45559923dcee986a: 存在仅依赖 s 的显式正 C_s，点态核上界 C_s m/(1+m|t|)^{2s}；若 2s>r+1，积分矩有独立 m 的统一界。 用真实有限几何和两端上界和 |t|≤1/m 的下界 2m/π，积分下界控制归一化；合并为显式 C_s=(π(1+π)/2)^{2s}/2。真实对称积分、指数差≥2 和有理函数原函数导出统一矩界 2C_s。
- 80–93 theorem h-e84581732e45f8cc: 带符号高阶 Jackson 近似算子是次数不超过 s(m−1) 的真实三角多项式。 实际 Bochner 区间积分、连续平移函数，Fourier 系数作为有界线性泛函与积分交换；用底层核真实有限频率带和整数 j≥1 消除所有带外系数。由 Mathlib Fourier 系数唯一重建有限 Fourier 和并属于实际跨度；所有非零 j 加权得本命题。
- 95–126 theorem h-4ed5f7f38fd70b0e: 任意整数 r≥1、所有连续 2π 周期函数和 n≥1，存在仅依赖 r 的正 C_r，高阶最佳一致误差 E_n(f)≤C_rω_r(f,1/n)。 真实最佳误差下确界、误差精确等于 (−1)^r 高阶差分核平均，实际区间积分不等式和统一矩界。令 s=r+1、m=n/s+1，完整控制次数与尺度，包括 m=1 低次数支路。另证 m=1 核均匀、每个正整数平移平均恰为零频均值，二项权和为1，并严格核对原文均值误差界 (1+πn)^rω_r，保证整个构造不缺小 n。
- 132–136 exercise h-93e75840b744dbce: 指数函数任意阶差分特征值、范数精确式、非零 k 模量两段公式以及 t 从正方向趋零的渐近等价。 实际 Fourier 单模特征值与范数一；|k|t≤π 时真实正弦单调性达到端点，|k|t>π 时 h=π/|k| 达到最大值；真正 Asymptotics.IsEquivalent 通过 sin~id 的 Mathlib 定理和乘幂得出。
- 138–142 exercise h-c08de8533b779fbf: 正 c,t 时 ω_r(f,ct)≤max(1,ceil c)^r ω_r(f,t)。 精确向上取整尺度，用实际几何平移算子分解逐点估计，再取上确界；完整覆盖 c≤1 和 c>1。
- 144–148 exercise h-621459609f41be5a: m=s=2 的归一化核恰为 (6+8cos t+2cos(2t))/(12π)，非负且质量一。 复用已冻结真实几何和平方余弦展开及积分正规化精确恒等式；独立代入 m=2 展开四次幂和 cos 双角恒等式，正规化积分为12π，原式和一般核的非负质量结论完全匹配。
- 150–154 exercise h-17851c06a286d628: 二阶 Jackson 的实际积分为 K(2f(x+t)−f(x+2t))，误差恰为 K(f(x+2t)−2f(x+t)+f(x)) 的积分。 实际 r=2 有限权展开、真实区间积分线性和高阶差分精确二项和给出两条原始等式。
- 156–160 exercise h-f82a070cc39e3996: 实际 cos((n+1)x) 在真实复三角多项式次数≤n 的最佳一致误差恰为1，因此实三角多项式情形同样锐。 保留答案的同一 2n+2 个峰谷采样点及严格交替实部条件，但以更直接的有限 Fourier 余根和式证明交替采样泛函在 n 次频率带上为零（而非 Laurent 零点计数）。真实几何和的根 z≠1、z^{2n+2}=1，乘权交替和零；误差<1 则每项实部严格正，矛盾。零多项式达到1，结论亦覆盖复系数而不限实系数。

Reuses frozen JacksonModulus (and its BestPolynomial, Alternation dependencies). No shared-entry change.
