# Approximation theory — Ch.73 actual weighted grid count grouped upper bound

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source lines93–109; no exercise counted.

- 93–109 theorem h-ce3fb50a9b0018b1: 实际带权网格点数不超过未去重真张量计数；真正有限 smooth 坐标预算 a(v)≤L，临界总层级 floor(L−a(v))，严格双射重排至原二项有限和。真实内层组合及几何和上界，固定总维数常数 C_d=2d^d，逐项拆分实际 w_i−1 余隙并由可和乘积几何级数得 N_L^w≤C_d·2^L(1+L)^(m−1)∏_{i∈S}(1−2^{−(w_i−1)})⁻¹。若某 smooth 权重=1，相关余隙级数非 Summable，而非宣称实际网格点数无限。 复用已验真实 lSplit/jIndex/aN，实际预算 sigma 枚举及有限 sum_equiv、真实临界层数与自然幂，正余隙几何级数按实际有限维重排，有限和受整个非负可和级数控制；只计93–109，不计后续下界或Ex3。
