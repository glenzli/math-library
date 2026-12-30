# Approximation theory — Ch.67 bilateral spectral exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Three source groups: §67.3, paired exercises3/4. Genuine bilateral sample coefficients; modulation and coefficient bridge; full odd residue representatives, continuous and discrete exact coefficient match, arbitrary-sample interpolation; Nyquist signs and exact nonzero indistinguishable entire function, explicit reduced truncation failure. Reuses frozen §67.1–2. No other objects counted. No shared entry change.

- 60–82 theorem h-ac4bf68f1ea719b4: 真实整数频率采样系数的精确双边混叠及解析误差界，奇数 N=2m+1 所有频率模 N 唯一代表，真实三角多项式系数/反演精确，任意数据奇数网格插值；偶数 N=2m 最高 ±m 同样本，对称降阶截断一般不插值。 通过实际解析调制 f(z)e^(−ikz) 的先验、系数位移和已验 §67.2 混叠，三角不等式及双边几何尾严格推出误差；奇数整数区间完整代表、有限傅里叶双向求和及偶数反例真实核验。
- 119–123 exercise h-ad3e8f63dd6595e2: 真实任意整数频率别名关系和误差，且对奇数点网格和任意支持 −m…m 的三角多项式，真实 Fourier 系数与样本系数都等于原系数。 整数差的模N可除性仅在差为零时成立，真正有限三角多项式；离散相位正交与实际连续 Fourier 积分正交，两种系数分别计算，复用主定理别名及误差。
- 125–129 exercise h-aecc008ed850709a: m>0 时偶数网格 ±m 两频率均取 (−1)^j，差是 2i sin(mz) 的非零整周期函数，所有采样为零；对称保留 |k|≤m−1 的反例不插值。 实际复指数相位及正负两侧精确等式；闭式正弦、整性、周期及非零见证 z=π/(2m)，与零函数完全同观测；对应主定理对称降阶失败的明确反例。
