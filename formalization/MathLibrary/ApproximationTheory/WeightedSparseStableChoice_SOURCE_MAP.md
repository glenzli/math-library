# Approximation theory — Ch.74 actual conservative level and joint error rate

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source97–104; no paired exercise claimed.

- 97–104 theorem h-1112c717ee3a2bab: 不受节点预算限制，固定d、指数和带权规则，真实保守层级L=ceil(log(M/δ)/(s log2))，0<δ<M时M·2^(−sL)≤δ，偏差项至多C₁δ(1+L)^(m−1)，噪声项恰证书C₂δ(1+L)^(d−1)；固定m≤d以及实际ceil对数上界给显式正常数R，实际综合证书及真实观察−积分误差均≤Rδ(1+log(M/δ))^(d−1)，对所有0<δ<M统一成立。 复用已验真实联合误差及已有精确对数ceil，直接证明临界维数≤总维数和R固定正性，保守选层的两项与实际误差上界。仅为固定规则保守误差证书，不声称实际最佳层或算法minimax。仅计97–104，不计Ex5。
