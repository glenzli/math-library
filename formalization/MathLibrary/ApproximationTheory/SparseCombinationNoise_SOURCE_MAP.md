# Approximation theory — Ch.72 common-grid noise and explicit finite combinatorial upper bound

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source object lines70–77; exercise3 not yet counted.

- 70–77 theorem h-b6c3548db8444c99: 真实公共稀疏网格上单值噪声，逐坐标张量实际权重非负且归一，单项误差≤δ；通过真实组合式及有限壳层纤维精确计数，导出两级显式组合数上界 δ Σ binom(d−1,m) binom(L−m+d−1,d−1) ≤ δ 2^(d−1) binom(L+d−1,d−1)。 任意函数与公共网格共享的同一噪声函数；只要求实际网格上误差有界，Q子网格真包含，利用真实权重常数响应与三角不等式；壳层按 L−总层级精确分组，单调性与Mathlib二项式和得到闭合常数。不计79行锐放大或完整习题3。
