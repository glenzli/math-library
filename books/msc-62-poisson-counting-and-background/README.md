# Poisson 计数与背景扣除

在信号窗口里数到的事件，可能有一部分来自背景。在对照窗口里也数一次，通常可以估计这部分背景，但两个窗口的曝光量未必相同。本册用虚构的计数实验说明怎样扣除背景、计算误差，怎样在样本很小时给出精确的显著性判断，以及怎样将不同条件下得到的多组计数合在一起推断。

## 正文

1. [第一章　两次计数，怎样把背景从信号里分开](01_on_off_poisson_counts.md)。区分曝光和计数强度，给出 on/off 的条件上尾检验、零计数边界、背景相减的均值和方差。
2. [第二章　曝光不同的多组计数怎样合并](02_stratified_poisson_inference.md)。按层固定总数，用多项式计算精确上尾，给出合层失效反例，并对共同信号与背景的速率比构造条件置信区间。

[习题解答](SOLUTIONS.md)

## 先修与接续

已知 Poisson 分布、二项计数和条件概率即可开始。两组正均值 Poisson 计数的条件化可参照《统计假设检验》第七章练习 7.5 及题解。本册在这一条件律上处理物理计数模型、零背景边界和分层。另可了解《数学成像》的计数似然以及《数学天文测光》的孔径计数与背景扣除。[练习 7.5](https://github.com/glenzli/math-library/blob/30e67305af06bad276e334e89dfead9a3ecbdbea/books/statistical-hypothesis-testing/07_conditional_exact_tests_and_similarity.md#L119) · [对应题解](https://github.com/glenzli/math-library/blob/30e67305af06bad276e334e89dfead9a3ecbdbea/books/statistical-hypothesis-testing/SOLUTIONS.md#L504) · [成像计数似然](https://github.com/glenzli/math-library/blob/30e67305af06bad276e334e89dfead9a3ecbdbea/books/mathematical-imaging/06_poisson_counts_and_nonnegative_likelihood.md) · [天文测光的孔径计数与噪声](https://github.com/glenzli/math-library/blob/30e67305af06bad276e334e89dfead9a3ecbdbea/books/mathematical-astronomical-photometry/04_aperture_counts_and_photometric_noise.md)

本册属于 MSC 62P35 统计学在物理中的应用。从有限计数模型还可继续研究带校准误差的曝光、多孔径的空间背景和平滑信号的强度估计。[MSC2020 分类表](https://zbmath.org/static/msc2020.pdf#page=168)
