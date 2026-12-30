# Exercise 33.2 — exact uniform finite-endpoint Riccati cutoff

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter 33 lines 71–75, paired answer 1844–1852, context 5–7 and 38–44. True hyperbolic functions, exact exponent identity and logarithmic comparison, direct uniform logical consequence of the given (33.5).

完整原题和配答：原题明确要求由前文式(33.5)给出充分时间，所以将(33.5)技术前提保持为原文的非负误差和双曲余切上界，而不假定目标误差已小于ε。使用真实 Real.cosh、Real.sinh 定义 coth，证明正时间时指数分母为正及精确双曲恒等式；由真实指数和对数的严格单调比较，双向严格证明原上界≤ε当且仅当T≥log(1+2a/ε)/(2a)，该阈值正且阈值处上界恰为ε。由(33.5)推出实际初始斜率误差的绝对值≤ε，且任意起始方向类型上的整族斜率均使用同一阈值和所有更长时间；无需额外轨道、常曲率或其他未知结论。不声称充分界对个别实际轨道也是必要，也不冒称已证明一般(33.5)或Anosov定理。

Exact source SHA256: 546fe98fae57cb3004303df17e4c437d77c67c22c30e624d2817a9de61708af9

Exact paired answer SHA256: 147b6641fc4a34c25b14d8e94a55695dacfa50ed9987a21e013f906bd79ed14d
