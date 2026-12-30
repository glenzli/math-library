# Approximation theory — Ch.66 conditional continuation exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: §66.2 and paired exercise2. Real prior class/closed disk ENNReal supremum from §66.3, three-circle and disk maximum from §66.1. Exact monomial construction and deterministic zero-data lower bound; explicit strict higher-exponent counterexamples for recovery and pairwise Hölder stability. No additional regularity on algorithm. Other sections not counted. No shared entry change.

- 34–62 theorem h-fc0c6f509161d1a3: 真实全纯先验类在闭圆盘的实际一致误差满足条件 Hölder 界 (2M)^(1−θ) ε^θ。用 k=⌈log(M/ε)/log(R/r)⌉ 构造 ±M(z/R)^k；整圈零数据可来自二者，任意确定恢复在 D_s 最坏误差至少 M(s/R)^k≥(s/R)M^(1−θ)ε^θ。 复用实际 tClass/tErr 与先前三圆及闭盘最大模；上界包括零噪声。证明完整整数上取整、内圈精确模及外盘极值、先验与相同零观测的最坏误差，允许任意无界输出。
- 129–133 exercise h-6d25047339058262: 在固定 M,r,s,R 下，对任意 β>θ 任意 C≥0 和任何可依噪声精度选择的算法族，存在允许噪声精度及真实先验函数、零观测使 Cε^β 上界失败。同样真实先验中存在一对函数使其内盘误差≤δ、外盘误差>Cδ^β。 实际单项式误差上取整界；以 ε=min(M/2,(A/(C+1))^(1/(β−θ))/2) 给出精确正数见证，证明严格幂级差；配答的内盘距离≤2ε及外盘精确距离为 2M(s/R)^k。复用本章完整 Hölder 上界；不把噪声下界误作精确常数。
