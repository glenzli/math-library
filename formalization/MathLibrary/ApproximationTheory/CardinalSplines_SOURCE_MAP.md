# Approximation theory — Ch.19 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Pinned Lean 4.29.1, Mathlib 5e932f97. Ten source objects, five paired exercise answers; exact spans and declarations in JSONL. Index convention n means order m=n+1.

- 7–13 definition h-4ffaf4be1f945722: 实际 B_m 与 M_m（Lean 自然数索引 n 对应阶 m=n+1）；B_1 为半开指示，递推等于实际 Lebesgue 卷积和区间积分。 不使用抽象公理化样条；Mathlib 的真实实线 Lebesgue 卷积、积分存在、半开端点零测等式。M_m 真正平移居中并满足对称区间上的递推。
- 15–23 theorem h-69fd18ff2afe8747: 任意阶基数 B 样条真实非负、拓扑支撑 [0,m]、归一积分1、内部严格正；m≥2 有 C^(m−2) 和截断幂闭式。居中样条真实支撑、分段多项式次数≤m−1、m≥2 对称，m=1 只在两端点非对称。 实际卷积质量 Fubini、支撑及内部正性积分；B₂ 区间重叠精确三角形；连续原函数微分和一般光滑度归纳；真实截断幂积分、Pascal 二项式合并与实际 ℝ[X] 分段多项式。精确索引 n=m−1；截断公式仅在 m≥2 使用。
- 27–32 definition h-326029967d170d64: 实际整数格点矩 D_q^(m)(t)，任意 q，精确有限支撑和任意紧区间统一有限求和；任意整数平移周期。 定义真实整数 tsum 并证明与实际统一有限带的和等价、可求和；整数加法等价重排证明周期，用局部固定有限和得到连续性（m≥2）。
- 34–55 theorem h-0c2ba82a53a6b47c: 真实中心格点矩：D_0=1（m≥1），D_1=0（m≥2），D_2=m/12（m≥3），D_3=0（m≥4）。 实际任意阶 q 离散卷积积分交换、统一有限带，无抽象假设；半开 M1 唯一格点，M2 两点精确公式，实际周期区间积分、二/三次矩展开和归纳；三次矩奇性及周期平均为零，不把奇性误当逐点零。
- 57–57 example h-82e0f7ff05f1a2e0: 二阶中心核在 t=1/4 的一次矩0、二次矩3/16，在每个整数位置 t 二次矩0。 真实两点权重公式与周期重排；不是从常数公式代入 m=2。
- 61–65 exercise h-ca6045a2ffc7213d: 实际卷积导出的 M2 三角形与 M3 分段式：内段3/4−x²，外段 (3/2−|x|)²/2，边界外0；±1/2 值1/2、导数∓1；±3/2 值和导数均0。 实际递推积分得到截断幂公式后化简具体分段，并以真 HasDerivAt 卷积微分得到全局导数及各结点衔接。
- 67–71 exercise h-dfbd084d15fe42a1: 二阶真实零/一/二次矩：t=1/4 时(1,0,3/16)，t=1/2 时(1,0,1/4)，二次矩均不等于 m/12=1/6。 从真实三角核有限两点和，不借用高阶常数公式。
- 73–77 exercise h-8b0a5bb625407af8: 三阶真实分段核在 t=0 的 −1,0,1 权重1/8,3/4,1/8；t=1/2 时仅0,1 非零各1/2；两点 D_0=1,D_1=0,D_2=1/4。 直接使用实际 M3 分段式与有限支持逐项求和；没有把一般矩定理作为校验公式。
- 79–83 exercise h-4cd5628bde8eff82: 四阶真实截断幂式 M4(0)=2/3,M4(1)=1/6,M4(2)=0；t=0 真实 D0=1,D2=1/3。 由真实闭式逐项计算，正负整数格点对称、其余权重为零，有限和直接核验，不调用一般矩公式。
- 85–89 exercise h-e42ca01cbb718bb8: 二阶 D3(t)=s(1−s)(1−2s)，s 为实际小数部分；周期平均0，t=1/4 实际值3/32≠0。 真实两点和及整数周期移位，核对称只使 D3 为奇函数，再以周期积分得到平均为0；非零显式反例证明不能直接推断矩恒零。

Independent project-local module importing only precise Mathlib dependencies; no shared entry mutation.
