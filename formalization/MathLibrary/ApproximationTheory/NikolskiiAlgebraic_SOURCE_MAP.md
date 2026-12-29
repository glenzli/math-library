# Approximation theory — Ch.54 exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Nine exact source-object groups including five paired exercises, with complete independent Markov prerequisite. Genuine algebraic polynomials, interval norms, endpoint Fejér and Chebyshev measures. Frozen local dependencies reused; no shared-entry change.

- 5–28 theorem [proved] h-9b728e89b08c8f8f: 实际复多项式的精确 Markov 导数界 n²、真实普通区间积分及范数、峰宽与质量下界、一般 Nikol’skii 逆向比较。 冻结第53章精确三角 Bernstein 界与实际余弦变换得到代数 Bernstein 加权导数界；T_n 零点 Lagrange 公式中交错权重与 U_{n−1} 幅值匹配，真实 Schur 界处理两端并以中间正弦下界补齐，联合严格证明一般复多项式精确 Markov 界。最大点峰宽及真实积分推导原文显式常数和次数。
- 30–64 theorem [proved] h-35bcb04894e6077d: 实际平方 Fejér 端点多项式、次数及值域，真实普通区间积分及显式上下界，完整有限与无穷 q 的次数指数不可降低。 复系数多项式由真实实系数 Chebyshev 有限和映射。实际 x=cos t 积分代换与真实正弦边界，证明原文近峰及幂尾常数，真实多项式族给不可改小的次数指数，未假定 Markov。
- 66–87 theorem [proved] h-6db9d737caa187ff: 真实归一 Chebyshev 密度、复多项式余弦搬移与有限频率、真实范数等距、有限/无穷范数逆向界及次数指数锐性。 实际 Mathlib measureT 乘 π^{-1}，有限 Fourier 频段封闭和正交系数，余弦偶性及真实积分变换；冻结第53章确切结论及原文未平方 Fejér 多项式给最优幂。
- 89–93 theorem [proved] h-a37f2d749a77952f: 两条真实同次数多项式差的 Chebyshev 精确 L²比较及普通区间 4n 比较，真实连续尖峰反例。 Chebyshev 比较由已验圆周 Parseval，普通区间由本章严格 Markov 证明及实际多项式差；任意固定正 L² 预算与任意高度的实际连续紧支集尖峰反例。
- 97–101 exercise [proved] h-1133151d6dd363e0: 通过真实 Markov 导数界推出 4n 的 L² 最大误差常数。 已验证实际 Markov 导数界，真实峰宽与积分质量推导原文显式 4n 常数并应用实际次数受控的多项式差。
- 103–107 exercise [proved] h-936f711d723448d4: 真实 m=2 的 F₂、P₂、Q₂ 具体多项式，普通测度 Q₂ 的 L¹=1/3 与 L²=1/√5。 具体有限 Chebyshev 和及真实复多项式求值，归一化普通积分仿射代换 u=(1+x)/2，真实幂积分。
- 109–113 exercise [proved] h-1bc2a5cebae7534b: 真实平方核幂尾绝对积分及未平方 p=1 真实对数积分。 真实 Ioi 上绝对可积的实幂原函数和区间 1/t 积分，原文常数及 log m 因子精确化简。
- 115–119 exercise [proved] h-9825f74c6ffa1187: 相同端点区域真实普通概率测度与 Chebyshev 概率测度精确值和 n²/n 缩放极限。 实际 Borel 限制 Lebesgue 与 Cheb measureT 积分，真实余弦单调区间逆像；半角 arcsin 公式及零点导数证明 n arccos 极限，原文常数 √(2u)/π。
- 121–125 exercise [proved] h-8944aa9b68de71c9: 从实际普通 L² 及一致残余误差推出 4n(ε+δ)+δ，另有任意高度连续尖峰严格反例。 真实 lpNorm、有限测度和 Minkowski，真实可测残余及逐点一致误差、差多项式与本章严格 Markov 证明；不要求 f 连续即可给逐点统一误差。无第二假设的真实连续尖峰反例完整。
