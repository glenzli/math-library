# 布朗面与矩形增量

一条布朗路径把时间段对应到随机增量。一张布朗面把同样的思想放到平面坐标矩形中：覆盖同一片区域的两个读数共享那片区域的噪声，互不相交的区域给出独立增量。本册从高斯白噪声构造布朗面，再证明连续版本和网格上的矩形平方变差。

对应 MSC2020 的 60G60。正文只用常见的二维平面型布朗面。[MSC2020，第 161 页](https://msc2020.org/MSC_2020.pdf#page=161)

## 正文

1. [矩形覆盖的面积怎样决定协方差](01_gaussian_area_and_rectangle_increments.md)。建立白噪声构造与矩形增量，计算切片和单调路径上的读数。
2. [从有限网格怎样得到连续曲面](02_dyadic_continuity_and_rectangle_variation.md)。用二进网格证明连续版本，比较片边变化与矩形平方变差。

[习题解答](SOLUTIONS.md)收录两章各五题的完整解答。

## 先修与接续

需要有限维联合正态、$L^2$ 正交基及 Borel–Cantelli 引理。已有高斯核和柱状噪声教材介绍这里使用的两种构造思路。[高斯核与连续路径](https://github.com/glenzli/math-library/blob/c14763b5f6f48a709528b90045f89647da105587/books/infinite-dimensional-probability/05_gaussian_kernel_continuous_paths.md) · [Hilbert 空间 Wiener 过程与柱状噪声](https://github.com/glenzli/math-library/blob/c14763b5f6f48a709528b90045f89647da105587/books/infinite-dimensional-probability/29_hilbert_wiener_trace_threshold_and_cylindrical_noise.md)

进一步可探究更高参数维数的矩形增量、空间和时间切片的不同性质，以及以白噪声驱动的随机偏微分方程。[Khoshnevisan，多参数高斯随机场讲义](https://www.math.utah.edu/~davar/epfl/notes.pdf#page=71)
