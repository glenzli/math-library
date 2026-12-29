# Exercise 24.2 — genuine affine conformal flat plane and noninjective local isometry

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter 24 lines 86–90 and paired solution 1465–1469. Context 7 and 68–73. Reuses already verified actual two-dimensional conformal metric and Gaussian curvature theorem; the actual exponential local isometry and noninjectivity are new.

严格原题及完整配对答案。真实整个欧氏二维开域，真实曲线商切向及实际光滑仿射势 a·x+b·y，依据已有真实坐标导数及线性/常值规则证明每一方向的一阶偏导是常值，真实 Laplace 零。由既有经过严格核验的实际平面共形度量构造和真实曲率定理直接复用精确结果，严格计算实际新高斯曲率为零，不把一般高维共形定理当作已证明。建立普通欧氏二维实平面与真实复数线的具体实际坐标线性等价，验证反向坐标与欧氏范数、实线性与真实连续线性等价。非零参数 (a,b) 严格证明 ζ=a−ib 非零。真正 F(z)=exp(ζz)/ζ 复光滑，利用真实复指数严格导数、复合和常值除法得实际严格导数 exp(ζz)，范数恰为 exp(ax+by)，严格导数非零；通过 Mathlib 精确逆函数定理构造实际复 OpenPartialHomeomorph，包含任意给定点，函数就是 F，在真实开放目标上逆函数 C∞。再将实际 F 写成真实欧氏平面映射，实际实 C∞ 和 Fréchet 导数来自动机中的真实复导数的实化及真实线性等价链式律，其作用精确为复乘 exp(ζz)，证明真实范数缩放和通过实际内积极化得真实双线性内积缩放。用真实非零复乘线性等价建立实际实 Fréchet 导数的连续线性等价，独立构造真实实平面开放局部同胚并核验其整个目标内实际 C∞ 逆。实际源开域曲线商微分经真实坐标识别恰为上述 Fréchet 导数；用实际曲线商坐标基和已验证欧氏内积读数逐任意源切向证明实际目标欧氏内积的真正微分拉回等于原实际共形度量，完整局部等距含义。实际非零周期 2πi/ζ 来自真实指数周期定理，对所有 z 证明 F(z+period)=F(z)，由两点不同证复数映射及真实实平面映射非单射。未假设局部等距或全局平直；不声称任意非平凡高维共形曲率公式。

Exact source SHA256: 257c8010de2282fd7c8c32a4f6c33b59172bc11311cbc9da686036b748d79b80

Exact paired solution SHA256: 5f87d87768cf5bdc09b234e93a5b519c81257c2e1c1705809300cfbd1c1f1dfb
