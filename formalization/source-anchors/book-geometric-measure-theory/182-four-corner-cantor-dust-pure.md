# #h-fad8fc8963dd9e80 四角 Cantor 集的纯一维不可整流性

定理 #h-10e5871ea21739ac（四角 Cantor 集）：$K=C\times C$ 是纯一维不可整流集。

**证明。** $C$ 的第 $n$ 层覆盖总长度为 $2^n4^{-n}=2^{-n}$，所以 Lebesgue 长度为零。任取 Lipschitz 曲线 $\gamma:I\to\mathbb R^2$，令 $E=\{t\in I:\gamma(t)\in K\}$。先对标量坐标函数 $\gamma_1$ 使用[带重数的长度公式](10_lipschitz_curve_area_and_multiplicity.md)：$\int_E |\gamma_1'|\,dt$ 等于一维像上的原像计数积分。像包含于 $C$，所以等式右侧为零，即使个别像点的原像有无穷多。对 $\gamma_2$ 同理，故 $\gamma'=0$ 在 $E$ 上几乎处处。再用向量值曲线的长度公式，得到 $\mathcal H^1(\gamma(E))=0$。只在直线子集上定义的 Lipschitz 参数也可逐坐标作 Lipschitz 延拓，并按有界区间计数，因此结论适用于通常的整流集定义。
