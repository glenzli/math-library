# Approximation theory — Ch.72 actual joint noise-bias certificate, explicit level and finite budget selection

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source object lines101–107 and109–115; exercise5 not yet counted.

- 101–107 theorem h-766812b1cfa51c17: 实际混合Fourier函数类的稀疏规则，真实同一公共网格有界噪声；联合真实误差 ≤ M K_(d,s)(L+d)^(d−1)2^(−sL)+δ 2^(d−1) binom(L+d−1,d−1)。 真实 xFunClass、zI、oA、rGrid 和真实已验 pK 截断上界、组合噪声上界，内核使用三角不等式，不引入独立噪声条件或虚构抽象误差。
- 109–115 theorem h-7453b665509960a7: 对于0<δ<M,s>1，明确选择 L=ceil(log(M/δ)/(s log2))；严格证明 M2^(−sL)≤δ 和该固定规则真实联合误差证书≤C_(d,s) δ(1+log(M/δ))^(d−1)，显式正 C。真实采样预算 B 的全部可行层级恰有限集，B≥1时存在最小证书层，不声称一般算法最优。 真实 Nat.ceil、log/exp幂缩放、实际rN d L≥2^L、零层恰一节点；利用组合数幂上界，显式常数与有限可行集选择，精确量词限定到固定规则的证书。没有把该证书宣称 minimax。独立不计Ex5。
