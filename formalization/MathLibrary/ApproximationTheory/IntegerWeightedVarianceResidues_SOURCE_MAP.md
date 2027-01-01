# Approximation theory — Ch.78 actual residue-normalized variance identity

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 34–53 only.

- 34–53 theorem h-4318e244910c74f1: 实际最大权重层 q 与非负余量 t 的精确双向有限重排、预算与模 M 余数约束，以及实际方差 S 的归一化恒等式。 沿用上一模块真实低权重坐标集、a(u)、D(u) 及高层实际归一计数 pB，定义由预算得到的 t=L−a(u)−Mq 与逆向 q=(L−a(u)−t)/M。在 M>0 下逐项证明预算、余数、商的精确等式及双向逆性；直接定义 E(u)=2^(a/M)D(u) 与 F_t=2^(t/M)c²，真实实数 rpow 证明 2^(L/M)2^(−q)=2^(a/M)2^(t/M)，随后有限和通过真正双射重排得到原文归一方差式（L≥1当然成立，Lean总运算也给出L=0恒等式）。不提前声称 L55–61 的可和性及其后余数极限。
