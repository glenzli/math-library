# Approximation theory — Ch.68 exercise5 exact threshold and numerical minimax effect

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. One complete exercise5 and answer; prior joint theorem reused, not counted again. The analytic equality threshold holds over real N, and first positive even N satisfies threshold with proof of minimality. Explicit 10 vs 40 sample rates and actual true minimax order for every even N >= 10. No shared entry change.

- 144–148 exercise h-5bd2c0b7ed1de066: a=2,b=1 时 θ=1/2，真实噪声率 √(Mδ)，采样率 M exp(−N/2)；0<δ≤M 时相等阈值 iff N=log(M/δ)，最小正偶数阈值显式给出并证明最小性。δ=M exp(−10) 时阈值 N=10，N=40 的采样率降为 M exp(−20)，噪声率 M exp(−5) 不变。 严格复用真实联合 minimax 定理，证明所有偶数 N≥10 时主导率确为 M exp(−5)，真实最坏误差上下界常数与 m 无关；N=40 的采样项严格小于噪声项。不是只比较脱离算法的标量。完整匹配配答3723–3734。
