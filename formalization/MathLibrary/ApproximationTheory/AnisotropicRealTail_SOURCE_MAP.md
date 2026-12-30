# Approximation theory — Ch.73 real threshold polynomial-geometric tail for every real T

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source lines49–61; no exercise counted.

- 49–61 theorem h-190145d5c8818e6b: 真实实阈值尾 H(T)=Σ_{n∈ℕ,n>T} binom(n+m−1,m−1)2^(−sn)，任意 m≥1,s>1 绝对可和；T<0 精确等于全级数，T≥0 精确等于整数阈值⌊T⌋尾，证明仅依 m,s 的显式正 C，使 H(T)≤C(1+max(T,0))^(m−1)2^(−s max(T,0)) 对一切实 T 成立。 复用第71章已验严格组合数多项式几何尾证明；利用 Nat.floor 的等价和有限维 m 常数缩放，证明底数2的指数地板损失≤2^s。只计独立完整原文49–61，不计实际临界方向重排或习题2。
