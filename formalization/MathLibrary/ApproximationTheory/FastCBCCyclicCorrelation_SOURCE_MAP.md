# Approximation Theory — Ch82.2 exact cyclic correlation identity

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Source L38–49, anchor h-f649c2f7a47dfe7e.

Ch82.2 L38–49 真实素数域循环编号、非零余数置换及实际新增贡献循环相关恒等式。 原文 L38–49：在真实素数域 ZMod p 的单位群上使用 Mathlib 有限整环单位群循环性及有限域单位数 p−1，证明实际存在 orderOf g=p−1 的生成元。对 g^a 的 canonical residue 定义原文 g^a mod p，并通过真实 Nat.cast_pow 和 ZMod.val_natCast 证明其等于整数代表幂模 p，非零且小于 p；用实际群指数模 orderOf 及 ZMod.val_mul 证明乘法取模精确成为指数模 p−1 的相加。对 Fin(p−1) 定义指数到 residue−1 的真实置换，证明全部非零余数的唯一编号和真实有限和重排（零节点单独）。定义实际样值数组 V_a=v_{g^a mod p}、U_a=φ((g^a mod p)/p)−1，从先前已验收真实直接候选求值 lCBCDirectCandidate=lCBCDelta 导出 pΔ(g^b mod p)=v_0[φ(0)−1]+Σ_{a=0}^{p−2}V_a U_{(a+b) mod (p−1)}，同时保留完全展开到真实前缀核乘积与真实核样值的等式。不声称原根寻找算法、L51以后 DFT、FFT、复杂度或精度。
