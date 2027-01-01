# Approximation theory — Ch.76 actual sparse-grid count asymptotic

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source 74–78 only.

- 74–78 theorem h-594362a699cdadde: 固定正维数，真实完整公共网格点数N_{d,L} ∼ 2K_d·2^L·L^{d−1}，系数严格为正。 直接复用前面通过核验的完整公共网格精确有限和与固定移位归一计数，零截断后的真实可数和由几何级数统一支配；Mathlib Tannery 给实际点数缩放极限2K_d。标准 Asymptotics.IsEquivalent 定理取正系数和非零充分大L，取得原真实渐近。只计74–78，不宣称后续乘积式或预算下界。
