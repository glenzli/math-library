# Exercise 48.5 — actual Gaussian drift and weighted Bochner

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter48 lines 187–191, answer2453–2457, context5–38/40–81/122–147.

完整原练习48.5及配答；任意Euclidean n实际坐标（有坐标即n≥1，原正文一般n≥2自然包含），正K。真实Euclidean Gaussian势采用已验收GaussianSoliton.potential/gradient/Hessian；线性坐标及任意线性组合确为实际Euclidean内积线性函数，实际Frechet导数/梯度常值、Hessian由真梯度Frechet导数定义且为零；原生Mathlib Laplacian通过其标准正交基二阶导数公式得线性函数真实Laplace零，常函数原生Laplace零直接复用。实际L=Δ−⟨∇f,∇u⟩、Γ=⟨∇u,∇v⟩、Γ₂=(LΓ)/2−Γ(u,Lu)直接定义并计算坐标特征方程、Γ=1、Γ₂=K>0，且推广全部线性形式；不假设原待证Bochner。真实Cartesian metric采用既有FlatJacobi.flatMetric、曲线商切空间lift与全坐标读取精确等于真向量分量，证明实际切空间配对等于内积；真实LC曲率为零，RicciCurvature.ricci取真实曲率endomorphism迹故为零，Bakry–Émery Ric_f=真实Ricci加真实Gaussian Hessian，得Ric_f=Kg。直接另核对原(48.5)坐标的Hessian平方+加权Ricci读数；证明坐标处处可找到更大值，真非恒定无最大值，连续坐标满射ℝ及紧集像有界给真实Euclidean非紧，所以紧流形严格界不适用、Hessian零并非恒定不矛盾。原题不要求Gaussian归一常数、L²域或非紧谱定理，不声明已证明它们。

Exact source SHA256: 9a88a3214f0300be708dd3ed366fd3e893035c7b117b741c8731b158b869ed88

Exact answer SHA256: 5c26085779dd45a5c8e2b074e59958177b5f767fecaac1fc34512dd5a1cb1569
