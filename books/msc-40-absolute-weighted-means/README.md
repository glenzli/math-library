# 带权平均的绝对可和性

一种带权平均趋于极限，并不意味着这些平均值沿途移动的总距离有限。改为要求增量绝对可和后，不仅能控制原读数的一阶带权偏差，还能直接比较不同权重定义出的绝对求和域。比较所需的单个比值可从两个方法在当期权重中所占的份额读出。

先修为实数列、级数、绝对收敛与有限求和。本文延续[《求和方法与 Tauber 定理》第五章](https://github.com/glenzli/math-library/blob/main/books/msc-40-summability-and-tauberian-theorems/05_absolute_and_strong_summability.md)对等权情况的讨论，处理任意非负权重的变化公式，并在严格正权重下建立两种绝对方法的包含判据。

## 正文

1. [沿平均值移动，总共走多远](01_variation_and_strong_weighted_means.md)：逐项计算平均的增量，得到绝对收敛的锋利上界、一阶强收敛，以及高阶带权偏差仍可发散的例子。
2. [只看当期份额，就能比较两种绝对方法](02_sharp_comparison_of_absolute_methods.md)：把平均到平均的变换换成增量到增量，精确计算每个输入增量造成的输出总变化，证明包含、保值与最优范数。

[习题解答](SOLUTIONS.md)

本册对应 MSC2020 的 40F05（绝对与强可和）、40D25（包含与等价定理）及 40C05（矩阵方法）。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=110)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
