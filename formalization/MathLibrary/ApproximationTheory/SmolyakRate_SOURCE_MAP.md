# Approximation theory — Ch.71 explicit sparse polynomial-geometric rate

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Source lines112–124; exercise3 lines171–175 and full answer3877–3897.

- 112–124 theorem h-bb61f2f4b19c6986: 真实显式 K_{d,s}=C_s^d/(d−1)! × 正整数多项式几何级数；精确尾移 n=L+j、隔板系数的阶乘上界、常数有限及稀疏积分误差 ≤ M K_{d,s}(L+d)^(d−1)2^(−sL)。 真实已验稀疏有限采样和逐层尾和；复用 Mathlib 多项式几何可和和 choose_le_pow_div，明确正整数尾的双射及逐项上界，不预设结论。包含 d=1 零次幂。
- 171–175 exercise h-f5aea9304a914f09: 完整题3配答：任意实际函数的矩形差值恒等式、真实 Fourier 乘子只能0或1，零频为一且非零频最终为零、主控积分极限、绝对可和全层总和、精确同层计数与二项尾和，阶乘上界和正整数多项式几何级数的精确显式 K 及最终速率。 全题配答复用已严格验收的真实有限样本网格、Fourier 级数和归一盒积分，以及本批实际 K 的严格推导；d=1 单列。
