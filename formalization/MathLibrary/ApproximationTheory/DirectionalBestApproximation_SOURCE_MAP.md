# Approximation theory — Ch.44 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Eight full objects including five paired exercise answers: true best-polynomial projection and right directional best error, true exact-contact n+2 interpolation error/direction, zero-residual homogeneity and two-sided criterion, all examples. Exact source/solution ranges and declarations in JSONL.

- 7–29 theorem h-bcd5d640cf15ed39: 任意非退化闭区间、实际次数≤n最佳多项式 P_n(f)、任意连续 v，E_n(f)>0 时真实右方向差商趋向接触集 max σ(v−q) 在全多项式限制空间上的实际最小值。 以真实唯一 best polynomial 和 Mathlib ContinuousMap、degreeLE 有限维子空间定义 P_n,E_n、q_t；前章强唯一方向界推出连续接触目标的 coercivity 且 q_t 有界，紧闭球上最小值取到；下界直接用原接触峰对 q_t 的逐点符号不等式，较原文子列法更简洁且无弱化。上界固定最优方向并复用真实 sup 范数右导数，完整 Tendsto。多项式扰动可整体平移且最佳误差不变。
- 31–53 theorem h-3645f78733a79ef4: 全接触集恰有 n+2 个互异点时，d_v 为真交错正权泛函，q_v 为满足 q_v(x_i)=v(x_i)−σ_i d_v 的唯一次数≤n插值，真实最佳误差与最佳多项式的右差商分别收敛到 d_v、q_v；例 f=x²,v=x³ 给 d_v=0、q_v=x。 从前章由完整 n+2 接触集推出真实有序交错；使用实际 Lagrange 全节点插值和最高系数公式，归一化交错权使该系数为零，并证明唯一。全部峰读数相等，从而任意方向目标恰分解为 d_v+B(q−q_v)。前章真实强唯一性给严格正 c⋅‖q−q_v‖ 下界，直接 squeeze 证明真实 q_t 在 sup 范数下收敛，不固定扰动后峰的坐标。完整例使用真实 x² 最佳、全峰、精确符号。
- 55–57 theorem h-30bfc122b9eed4c3: 若 f 属于实际多项式限制空间，则任意连续 v 与实数 t 满足 E_n(f+tv)=|t|E_n(v)（含 t=0）；真实左右误差差商分别为 −E_n(v)、E_n(v)。 直接在真实 submodule 中用 f+tP_n(v) 候选给上界，t≠0 时用 t⁻¹(P_n(f+tv)−f) 给反向下界，t=0 直接成立。左右真实过滤器逐点化简差商，不误用非零残差的符号集。
- 61–65 exercise h-1d0ca67ab2886cf9: 真实 r=x²−1/2 在[-1,1]，沿 x、−x、1−2x² 的 sup 范数右方向导数分别 1、1、−1；沿 x 的左导数为−1，因此两侧导数不存在。 复用已证最佳常数，独立确定全接触集恰为 −1,0,1 并计算 σ=+−+；计算三组逐节点方向值及极大值取到，真实 o_direction 给右极限。负步长经过 t↦−t 将左过滤器映到右过滤器，严格得到左极限和双侧极限不可能。
- 67–71 exercise h-0dbdbc43aa6c3290: x² 与一次以下逼近沿 v=x⁴ 的 d_v=1/2、q_v=1/2；对整个 t≥0 精确最佳误差 (1+t)/2、最佳多项式常数 (1+t)/2。 真实节点正权和插值目标精确算出方向；直接利用任意 x∈[-1,1] 上 0≤x²+t x⁴≤1+t，证明常数候选全区间范数并由三点精确等幅交错推出唯一最优。因精确公式为仿射且一般方向定理给两个 Tendsto，二者严格一致。
- 73–77 exercise h-798c7c5d7264cc36: 当任意连续 v 在 −1,0,1 处取 −3,1,5 时，误差方向 d_v=0，多项式方向 q_v=1+4x；不需 v 的可微性。 全空间实际 ContinuousMap，无可微前提；逐节点计算正权泛函与实际一次多项式插值，复用一般右方向导数及唯一性，给出误差和最佳多项式 sup 范数下真实 Tendsto。
- 79–87 exercise h-c2880bc506c31091: v=x(1−x²)，真实最佳误差右导数0；对每个 |t|≤1，0≤E_1(x²+t v)−1/2≤t²/4。只主张上界，不主张二次系数等于1/4。 真实三接触点 v 均为零，交错泛函 L 给任意 t 的误差下界及右方向极限0；真实全区间候选常数1/2，使用 |t|≤1、|x|≤1、x²−|t||x|≥−t²/4 配方，严格给残差上下界及真实 norm 上界。
- 89–93 exercise h-28d7d5dbd6637bd0: f 属于 P_n 时，沿任意连续 v 的实际两侧误差导数存在当且仅当 v 也属于 P_n。 复用本章真实全实数缩放等式与左右差商；若两侧 punctured-filter 极限存在，由两非平凡单侧过滤器的极限唯一性得 E_n(v)=0；已证最优多项式真实取到，零误差与属于 P_n 等价。反向每个差商恒为0，严格证明双侧极限。

Reuses frozen OptimalStrongUnicity, StrongUnicity, LagrangeStability, Alternation, BestPolynomial; no shared-entry change.
