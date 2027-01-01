# Approximation Theory — Ch80.2 exact fractional-power deterministic bound

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Source L36–41, anchor h-7b5327ceb25f214c.

对 0<λ≤1 非负有限和及无穷和的分数幂次可加性，及任一真实素数格点生成向量在 1/(2s_*)<λ≤1 下实际确定性最坏误差的 2λ 次幂不超过非零对偶频率逆权重的 λ 次幂总和。 由 Mathlib 已固定的非负二项分数幂次可加性，用有限集合归纳推出非负实数与扩展非负实数有限和界；进一步对真实 finite-subset 有向网用连续 rpow 与序闭性传到 HasSum 极限，实数版本显式要求两个可和性，扩展非负实数版本允许无穷值。利用已验收的真实最小光滑度 s_*≤s_i 且 s_*>1/2，临界 λ 条件精确推出 λ>0 与每个 s_i λ>1/2。实际逐坐标积权重的 λ 次幂等于逐坐标光滑度乘 λ 后的权重，故全整数频率 w^{-λ} 确实可和，限制到真实非零对偶 subtype 仍可和。使用已严格验收的实际积分误差 Hilbert 单位球上确界 lEDet 的平方根公式及与平移无关的定理，将 E(Z) 定义为真实零平移上确界并证明所有平移相同。真实 lEDet^(2λ)=lDetMass^λ，应用实数无穷和次可加性与 rpow_neg_eq_inv_rpow，即得原公式；没有把仅形式上存在的实数 tsum 当作收敛和。
