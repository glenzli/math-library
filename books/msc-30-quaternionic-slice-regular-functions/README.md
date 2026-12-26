# 四元数切片正则函数

四元数有无穷多个可充当复数虚单位的元素，每一个都给出一张包含实轴的复平面。从实轴上的一个幂级数出发，可以在所有这些平面上同时得到全纯意义的延拓。乘法的顺序随后决定函数是否保持这种正则性，也改变了零点从哪条线扩展到整张球面。

## 正文

1. [复平面怎样在四元数球内拼起来](01_quaternionic_slices_and_power_series.md)。从四元数的矩阵实现进入切片上的 Cauchy–Riemann 方程，证明同一组右系数和两点表示公式。
2. [乘法换一种顺序，零点会走到哪里](02_regular_product_and_spherical_zeros.md)。从幂级数系数定义正则乘积，计算因子零点在同一共轭球面上的移动，并辨认球面零点的二次因子。

[习题解答](SOLUTIONS.md)随两章给出矩阵、幂级数、乘法和零点的计算练习。

## 先修与出处

需要一元复分析中的 Cauchy–Riemann 判据与圆盘上的 Taylor 展开。实全微分存在时，Cauchy–Riemann 条件与复可微等价。圆盘上的全纯函数在该盘内有唯一的 Taylor 展开，系数等于圆心的各阶导数除以阶乘。这两项分别见本书系《复分析》命题 1.5、定理 4.3 及命题 4.6。第一章仅把它们用于同一个切片上两份普通复值函数。

四元数切片正则性的定义和圆球上的理论见 Gentili 与 Struppa, *A new theory of regular functions of a quaternionic variable*, *Advances in Mathematics* 216 (2007), 279–301。两章在以零为中心的开球中建立所用结论，取 MSC2020 30G35 的入门范围。[原论文](https://doi.org/10.1016/j.aim.2007.05.010)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
