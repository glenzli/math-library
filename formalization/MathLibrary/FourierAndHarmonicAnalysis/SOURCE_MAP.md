# 傅里叶与调和分析的 Lean 来源

Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。来源索引分别固定教材修订 `5d7c62adc0ad973366769a3ffee6ac7126f478d8` 与 `6f4b415d6c45dd7d20e41ce8e4eee7ab393280f4`，记录原书及配答的字节区间、SHA-256、语义范围和传递公理。

| 原书对象 | 证据 |
| --- | --- |
| [命题 2.6](../../../books/fourier-and-harmonic-analysis/02_dirichlet_and_fejer_kernels.md#L92) | `FejerKernel` 对应平方公式、实值偶性、单位质量、尾界、频率权重与周期 Bochner 卷积。`DarbouxIntegral` 从项目的 Darboux 积分证明实、复值函数的 Bochner 区间可积性及积分值相等。仍待从周期输入推出卷积和 Fourier 系数被积函数的 Darboux 可积性，状态为 `partial`。 |
| [练习 2.1](../../../books/fourier-and-harmonic-analysis/02_dirichlet_and_fejer_kernels.md#L186) | `FejerKernel` 证明单频系数、两种截断情形、全实轴误差上确界与零频，并覆盖完整配答。 |
| [命题 3.11](../../../books/fourier-and-harmonic-analysis/03_l2_parseval_and_projections.md#L159) | `ContinuousMap.toLp_denseRange` 与 `span_fourierLp_closure_eq_top` 直接对应归一化圆周上两项 $L^p$ 稠密性，$1\le p<\infty$。 |
| [推论 3.12](../../../books/fourier-and-harmonic-analysis/03_l2_parseval_and_projections.md#L171) | `hasSum_fourier_series_L2` 与 `tsum_sq_fourierCoeff` 直接对应普通对称部分和的均方收敛与 Parseval 恒等式。回放核对频段、系数相位及归一化。 |
| [练习 4.2](../../../books/fourier-and-harmonic-analysis/04_translation_continuity_and_approximate_identities.md#L191) | `PeriodicConvolutionCoefficients` 证明实际圆周卷积的 $L^2$ 归属、带相位二重积分的绝对可积性和所有整数频率的系数乘积，覆盖完整配答。 |
| [练习 4.3](../../../books/fourier-and-harmonic-analysis/04_translation_continuity_and_approximate_identities.md#L201) | `SingleModeConcentration` 证明单频卷积的实际 $L^2$ 误差、远弧质量估计及双向判据，覆盖完整配答。 |
| [练习 4.4](../../../books/fourier-and-harmonic-analysis/04_translation_continuity_and_approximate_identities.md#L207) | `SignedApproximateIdentity` 证明实值有符号圆周核在统一 $L^1$ 界与绝对质量集中下的 $L^2$ 强收敛，并核对非负归一化时的范数一。覆盖完整配答。 |
| [练习 4.5](../../../books/fourier-and-harmonic-analysis/04_translation_continuity_and_approximate_identities.md#L217) | `FejerL2SharpError` 证明 Fejér 卷积在 $L^2$ 单位球的上确界为一，第 $n+1$ 个字符取到该值，而每个固定输入的误差趋于零。覆盖完整配答。 |
| [练习 5.1](../../../books/fourier-and-harmonic-analysis/05_fejer_sums_and_uniform_convergence.md#L130) | `FejerPolynomial` 证明原多项式的五个非零系数、两项指定平均、一般平均、在零处取到的全实轴误差和最后普通部分和，覆盖完整配答。配答在本批复核的工作树中修正了指数正交关系的章号，来源索引保留两份哈希。 |
| [命题 5.2](../../../books/fourier-and-harmonic-analysis/05_fejer_sums_and_uniform_convergence.md#L17) | `FejerKernel` 覆盖第 5 章 Lebesgue 条件下的普通与平均部分和卷积、Fejér 核的两种展开、带内乘权和带外系数消失。 |
| [命题 5.3](../../../books/fourier-and-harmonic-analysis/05_fejer_sums_and_uniform_convergence.md#L33) | 直接沿用 `FejerKernel` 的正性、偶性、归一化、正弦商及逐点尾界，按 $N=n+1$ 核对教材表述。 |
| [例题 5.4](../../../books/fourier-and-harmonic-analysis/05_fejer_sums_and_uniform_convergence.md#L47) | `FejerPolynomial` 对齐原平方多项式和内联解答。普通一阶部分和在零点为 $-1/2$，同阶 Fejér 平均全轴至少为 $1/2$。 |
| [定理 5.5](../../../books/fourier-and-harmonic-analysis/05_fejer_sums_and_uniform_convergence.md#L65) | `FejerUniform` 由正核的收缩性、单频收敛和三角多项式稠密性推出连续周期函数在全实轴上一致收敛。 |
| [练习 5.4](../../../books/fourier-and-harmonic-analysis/05_fejer_sums_and_uniform_convergence.md#L154) | `FejerLocal` 证明连续开集内紧集上的一致收敛。远处项只用归一化周期 $L^1$ 范数、紧集最大值和逐点核尾界，覆盖完整配答。 |
| [练习 6.2](../../../books/fourier-and-harmonic-analysis/06_real_line_fourier_transform_and_convolution.md#L117) | `SquarePulseConvolution` 用区间交集长度证明逐点三角卷积及可积性，再由 $L^1$ 卷积公式计算非零频和零频。覆盖完整配答。 |
| [练习 6.3](../../../books/fourier-and-harmonic-analysis/06_real_line_fourier_transform_and_convolution.md#L123) | `GaussianShiftScaleModulation` 证明原函数的 $L^1$ 可积性和完整变换公式，相位与高斯项均使用 $\xi-b$，覆盖完整配答。 |
| [定理 6.4](../../../books/fourier-and-harmonic-analysis/06_real_line_fourier_transform_and_convolution.md#L45) | `Real.zero_at_infty_fourier` 与实线 Fourier 变换公式直接对应原书的归一化和极限。 |
| [练习 6.4](../../../books/fourier-and-harmonic-analysis/06_real_line_fourier_transform_and_convolution.md#L129) | `GaussianConvolutionWidths` 用配方及实线高斯积分证明逐点卷积和绝对可积性，再分别比较两侧的 Fourier 变换。覆盖完整配答。 |

[Fejér 核与实线极限的索引](../../source-anchors/book-fourier-and-harmonic-analysis/fejer-kernel.jsonl) · [三角多项式练习索引](../../source-anchors/book-fourier-and-harmonic-analysis/fejer-polynomial.jsonl) · [第 5 章 Lebesgue 卷积索引](../../source-anchors/book-fourier-and-harmonic-analysis/fejer-lebesgue.jsonl) · [一致收敛索引](../../source-anchors/book-fourier-and-harmonic-analysis/fejer-uniform.jsonl) · [截断符号例题索引](../../source-anchors/book-fourier-and-harmonic-analysis/fejer-nonnegative-example.jsonl) · [局部一致收敛习题索引](../../source-anchors/book-fourier-and-harmonic-analysis/fejer-local-uniform.jsonl) · [圆周稠密性与 Parseval 索引](../../source-anchors/book-fourier-and-harmonic-analysis/circle-density-and-parseval.jsonl) · [高斯变换习题索引](../../source-anchors/book-fourier-and-harmonic-analysis/gaussian-shift-scale-modulation.jsonl) · [高斯卷积习题索引](../../source-anchors/book-fourier-and-harmonic-analysis/gaussian-convolution-width.jsonl) · [方脉冲自卷积索引](../../source-anchors/book-fourier-and-harmonic-analysis/square-pulse-convolution.jsonl) · [单频集中判据索引](../../source-anchors/book-fourier-and-harmonic-analysis/single-mode-concentration.jsonl) · [圆周卷积系数索引](../../source-anchors/book-fourier-and-harmonic-analysis/periodic-convolution-coefficients.jsonl) · [Fejér 单位球精确误差索引](../../source-anchors/book-fourier-and-harmonic-analysis/fejer-l2-sharp-error.jsonl) · [有符号近似恒等索引](../../source-anchors/book-fourier-and-harmonic-analysis/signed-approximate-identity.jsonl)
