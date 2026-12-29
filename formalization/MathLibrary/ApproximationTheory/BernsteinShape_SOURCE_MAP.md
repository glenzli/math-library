# Approximation theory — Ch.23 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Ten source objects, all five paired exercise answers; exact spans/declarations in JSONL. For theorem 23.2 the actual closed-interval uniform derivative convergence is proved by a higher-order mean-value argument, not an assertion that the multivariate integral/probability representation is separately formalized.

- 14–21 theorem h-1a69a925d0f8de9d: 任意真实有限 Bernstein 读数 a_k 形成的多项式，其每阶 0≤r≤n 的真实解析导数精确等于 n 的下降乘积乘次数 n−r 的 Bernstein 加权第 r 阶前向差；在两端同样成立。 复用 Mathlib 实际 bernsteinPolynomial、标准基函数导数及越界零，不另造基；逐项求导与有限换指标严密，真实 polynomial derivative 迭代与解析 iteratedDeriv 桥接；连续函数限制和第一章原对象一致。
- 23–23 remark h-81d4bec5e8ad239b: 任意合法次数，对有限读数相邻差非负曲线不减，第二差非负曲线凸；原函数凸时等距网格中心凸性蕴涵此条件；固定 r 阶差统一同号则真实 r 阶导数同号。 使用真实基函数非负和下降乘积公式，仅要求有效有限格点差的符号；Mathlib 真实导数判据给区间 MonotoneOn、ConvexOn，并以原区间凸性定义给第二差。
- 27–46 theorem h-1fac8dc7de16c001: 固定任意阶 r，若真实 f 在闭区间满足 ContDiffOn ℝ r（端点按区间单侧导数），其真 Bernstein 多项式解析 r 阶导数在 C([0,1],ℝ) 一致收敛到 iteratedDerivWithin r f；对 m≥r 的全部 0 至 m 阶结论成立。 采用与原文积分概率证明不同的精确高阶差分中值定理：在真正闭区间连续且内点具有真实导数的链上逐次 MVT，存在真实 ξ∈[k/n,(k+r)/n] 使 n^rΔ^r=f⁽ʳ⁾(ξ)。再证明 ξ 距归一化 (n−r) 网格点≤r/n，Heine–Cantor 一致连续比较与 Mathlib Bernstein 原极限、下降乘积比趋一，得到真正 supremum norm 一致收敛；不把原文式(23.2)的多重积分或式(23.3)的概率期望单独计为已验证对象。
- 48–48 remark h-bcdd55cf55781b89: 任意 r≤n，若实际有限读数各点误差≤η，前向 r 阶差绝对误差≤2^rη，真实 Bernstein r 阶导数差的统一上界为下降乘积乘2^rη。 针对实际有限格点 k≤n 证明逐次相邻差只利用[k,k+r]数据，线性差分和真实解析导数公式加权；全序列任意有界版也成立，不因延伸固定有限采样而强化原假设。
- 52–61 theorem h-4bb83115ce5c6e70: 任意凸 f 在真实闭区间、n≥1，每点 f(x)≤B_{n+1}f(x)≤B_nf(x)；严格凸且 0<x<1 时后一个不等式严格；凹函数方向反转。 真 Bernstein 基平均与第一章原网格一阶矩、Mathlib Jensen 得第一不等式；以精确升阶基恒等式和相邻网格凸系数代替原文删样概率证明，左右端点权处理完整、内点严格凸组合严格，并利用第1个有效内格点正概率基权取得严格和；凹取负函数。
- 65–69 exercise h-7ec63b496f11afed: 三阶读数 0,1,3,6 的实际多项式 3x+3x²、一阶差1,2,3、二阶差1,1；真正导数3+6x与6、整个闭区间严格递增和严格凸。 实际有限读数多项式展开并证明解析导数表达，再用严格导数和严格凸判据；不以数值代替精确运算。
- 71–79 exercise h-e23fd2525461e7c8: 任意 n≥1、真实闭区间 C¹ 的 f，若实际单侧端点导数 Lipschitz 常数 L，则逐点/统一误差≤L(√(n−1)/(2n)+1/n)，左端精确 (B_nf)′(0)=n(f(1/n)−f(0))。 闭区间真实一阶 MVT 含 n=1，离散样点距离精确分解为 |k−(n−1)x|/n+1/n；真实标准未归一 Bernstein 方差（n−1=0也成立）与有限 Cauchy–Schwarz 给平方根精确常数；端点实际基值及多项式导数等式。
- 81–85 exercise h-bb021102000c4083: 真实折角函数 f(t)=|t−1/2|，B₂ f=B₃ f=1/2−x(1−x)，函数凸但非严格凸。 按真实有限基公式展开两个多项式；凸性由实绝对值三角不等式，在实际线性小段用不同端点的凸组合反驳严格凸。
- 87–91 exercise h-f5486fd5e770677d: 任意固定 n≥1，连续真实 f=sin(2πnt) 在所有网格处为零，B_n f 恒零但 f 既非不减也非不增；反之同一连续函数所有 n≥1 的 B_n f 不减，f 自身不减。 真实数学正弦及整数 π 零点，区间内明确 1/(4n)、3/(4n) 极值 ±1，及0、1/(4n) 上升；真实有限多项式零值；普通 Bernstein 一致收敛通过实际逐点 eval 保序极限。
- 93–97 exercise h-4c5b43e8e647efcf: 任意 n≥2，对任何原读数与有限 η 有界噪声，最大二阶导数差≤4n(n−1)η；真实误差序列 (η,−η,η,0,…) 在 x=0 精确达到此上界。 实际有限读数差的二阶差分界乘真实下降乘积，实际一般加性扰动多项式解析导数差；0点仅样本首个二阶差，真实有限序列见证和等式。

Independent new module using the frozen BernsteinBounds and standard Mathlib objects; no shared entry mutation.
