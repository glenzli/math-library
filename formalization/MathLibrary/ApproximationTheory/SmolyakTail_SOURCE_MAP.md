# Approximation theory — Ch.71 sparse truncation exact layer count and tail bound

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Source lines97–111, distinct from subsequent exact K_{d,s} proof and exercise3. Exact Mathlib stars-and-bars reused.

- h-a105ccf935742bac: 真实总层级截断 A_L 的有限采样；每层非负整数多指标数量恰为 binom(n+d−1,d−1)，对正维数全部 L 证明原显式二项系数几何尾和误差上界及其可和性。 以 Mathlib Sym 多重集合与实际同层坐标总和子类型的精确等价复用隔板法（不重复不相关的组合定理计数），实际有限 nRect 过滤获得全部稀疏层级；已证积分=全层和，绝对可和的补集尾和按 mLevel 真正 fiberwise 分组；逐层界按实际 oCount 聚合。原后半显式 K 常数与习题3另批。
