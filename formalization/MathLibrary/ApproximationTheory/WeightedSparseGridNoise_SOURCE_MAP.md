# Approximation theory — Ch.74 true weighted common-grid noise bound

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source49–55 only; no exercise count.

- 49–55 theorem h-3a4292df5d93f753: 真实加权公共网格为全部允许张量网格的并，实际张量均值权重非负且归一；同一公共节点单值噪声模长≤δ，真实每个张量均值扰动≤δ；真实规则差通过组合式得≤δΣ_{j∈B}|c_j|≤δ·2^(d−1)|B|。 任意正实权重的uIndex真实公共网格并及成员，旧aGrid桥仅w≥1；复用已验真实归一的aWeight以及实际加权边带展开u_band_formula、整数系数界v_coeff_bound，单一公共网格逐点约束和两级严格三角界，附实际多项式上界。仅计49–55，line57精确合并权重/Ex3尚未覆盖。
