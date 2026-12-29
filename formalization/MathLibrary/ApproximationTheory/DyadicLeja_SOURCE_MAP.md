# Approximation theory — Ch.61 exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Nine exact source-object groups including five paired exercises. Actual arbitrary finite node polynomials and maxima, infinite dyadic Leja sequence, exact unit roots, population-count maximum, unit-modulus factorization and strictly positive exterior infinite-product bound. No global entry change.

- 5–19 theorem h-333d0002a0437dbd: 真实闭单位圆盘及首一节点多项式的定义，紧性保证最大模达到且正，非恒定最大点在边界，新点不同于任意旧节点。 定义实际复多项式及最大模集合的 sSup；由无限开圆盘、首一非零及有限根性质证明正最大模；复分析最大模原理与多项式次数精确排除内部最大点。
- 21–39 theorem h-997b56a6b9d5e951: 真实旋转递归列表及实际无限前缀，完整二进块是全部单位根，实际每步满足 Leja 最大模性质。 单位旋转的 M 次幂为负一使两组互斥，递归列表具有长度、前缀、无重复、根集合精确性质；实际无限序列与所有足够长列表一致，节点模为1且互异。递归分解同时取得两因子界，逐块归纳证明全体贪心步。
- 41–55 theorem h-d99ec4ca22f48ff9: 任意自然数前缀的真实圆盘最大模恰为 2 的二进位一数量次幂；二的幂前缀最大值2，全一位前缀达到 n+1。 真实标准二进索引与位数；严格最高位分拆及递归最大模，强归纳给出公式；全一位递推精确达到上界，一般线性界由自然数位数归纳闭合。
- 57–81 theorem h-b315f38dd5f37bc8: 实际节点多项式按每个二进位分解为单位模常数因子；任意 R>1 外部圆下界 Rⁿ C_R。 二进最高块和旋转的精确次数抵消；归纳给出实际多项式恒等式及所有常数模长1。逐因子反三角不等式、正的实际实数无穷乘积、其对有限子积的下界，得到一般外部圆估计。
- 85–89 exercise h-5677618fc6fa82df: 真实八点递归列表顺序，精确 w₄(z)=z⁴−1 和 w₈(z)=z⁸−1。 实际前缀单位根多项式恒等式；旋转因子实为−1、i、exp(iπ/4)，八点列表逐项精确计算。
- 91–95 exercise h-c7433dd0990babeb: 真实旋转节点分解式与两个因子最大模同时取得，任意 r<M 成立。 有限积按区间分拆和逐项旋转重写，候选完整旋转点的 M 次幂为−1，精确取得第一因子2和第二因子原最大模；显示任意圆盘点均满足两因子上界。
- 97–101 exercise h-5d244f34f2c407c9: 实际 n=5,7,8,13 的最大模 4,8,2,8；所有 n 精确线性上界 n+1。 使用真实 Mathlib 二进支持与位数计算，位数二次幂由最高位分解归纳得≤n+1；精确边界全一位可达。
- 103–107 exercise h-790677d4cc65516f: 实际 w₃(z)=(z²−1)(z−i)，w₅(z)=(z⁴−1)(z−exp(iπ/4)) 与单位模常数核对。 真实前缀积、旋转因子、恒等式，实际复多项式两例；三个相关常数的模长精确为1。
- 109–113 exercise h-c4ec0c6eae615010: 真实 C_R 正性及其有限子积下界与外部圆估计；R=2 取得 C₂≥1/8。 几何级数支配实际 R^{-2^k} 可和；精确对数不等式及 Mathlib 对数级数与真实 tprod 关系严格证明正性。有限积归纳估计、R=2 首两项加可和尾界、实数乘积极限取得1/8。
