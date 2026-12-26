# 双指标矩阵的正则求和

一张无限数表在右下角趋于同一个值，边缘的若干行列却可能毫不稳定。用一个四指标矩阵对这张表加权时，哪些边缘误差最终会被忘掉？若输入全局有界，读数只须把靠近边缘的绝对权重压到零；若不加这一有界要求，趋零的权重仍可能乘上足够大的边缘值。

先修为数列、有限支撑线性泛函及一致有界原理。[《求和方法与 Tauber 定理》第四章](https://github.com/glenzli/math-library/blob/main/books/msc-40-summability-and-tauberian-theorems/04_multiple_series_and_regular_convergence.md)讨论双级数的正则收敛与迭代求和，本书改为把双指标数列本身当作输入，比较不同加权核对其极限的作用。用到的一致有界原理见[《泛函分析》第七章定理 7.5](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/07_baire_category_and_uniform_boundedness.md)。

## 正文

1. [测试一个格子，为什么不够](01_bounded_rectangular_regularity.md)。证明有界双列的保极限判据，分清单格权重、固定行列的绝对质量以及共同尾部的行范数。
2. [边缘允许无界以后，权重仅仅趋零不够](02_unrestricted_strips_and_tensor_means.md)。证明任意收敛双列所需的精确截断条件，应用于矩形平均、尾矩形及两个一维方法的乘积。

[习题解答](SOLUTIONS.md)

本书使用 MSC2020 的 40B05（多指标数列与级数）、40C05（矩阵方法）与 40D05（直接求和定理）。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=109)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
