# Approximation theory — Ch.72 complete numerical sparse-budget exercise and eventual growth of actual certificate

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Exercise5 lines143–147 and full answer4011–4023; source line99 not counted.

- 143–147 exercise h-da8e0db65ea12249: 完整配答：真实δ=2⁻¹⁶、s=2,M=1,d=2的ceil层级L=8；实际差层两个轴与内部正分量严格计数、全部真实N_L=(L+2)2^(L−1)（L=0用实幂）、N8=1280；真实组合噪声证书9/32768、线性增长；实际截断项单调下降、趋0，证明联合证书最终随L严格增长。 由实际sTwoLevel的有限和分拆轴边界及内部常数项，归纳2 N_L=(L+2)2^L，无Nat负指数错误；真实ceil与log2精确算出L8；正项比较和指数衰减严格证明证书确实最终增大，不是仅定型解释，未计99行。
