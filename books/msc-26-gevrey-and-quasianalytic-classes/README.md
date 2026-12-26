# Gevrey 光滑性与准解析类

一个函数在接缝处的每阶导数都可以为零，但接缝另一侧仍可能有非零值。若给所有阶数的导数加上一列统一权重，就能量化这种平坦接缝能够有多光滑，也能辨认哪些权重仍由一个点的 Taylor 数据决定整个函数。

## 正文

1. [一个平坦接缝有多光滑](01_exact_gevrey_order_of_flat_functions.md)。用 Cauchy 估计与 Taylor 余项求平坦模型的精确 Gevrey 阶，并构造相同阶的紧支撑函数。
2. [导数界何时允许一个紧支撑函数](02_denjoy_carleman_criterion.md)。用盒核卷积构造紧支撑函数，再用 Bang 层级估计证明对数凸权重的 Denjoy–Carleman 判据。

[习题解答](SOLUTIONS.md)包括缩放、卷积、对数权重和零点积聚的精确计算。

## 先修与出处

需要实变量 Taylor 余项、一元复分析的 Cauchy 系数估计和可积函数卷积。Cauchy 系数估计见本书系《复分析》命题 4.5。卷积部分使用 Lebesgue 积分、Fubini 和一致收敛下的基本积分论证。Gevrey 阶按 $A^n(n!)^s$ 作为完整导数界，第二章的一般权重 $M_n$ 同样已经包含所需阶乘因子。

Gevrey 类的背景参见 Rodino, *Linear Partial Differential Operators in Gevrey Spaces*（1993），第一章。盒核构造与 Denjoy–Carleman 判据可查 Hörmander, *The Analysis of Linear Partial Differential Operators I*，第 1.3 节。第二章所用 Bang 估计见 Nazarov、Sodin 与 Volberg（2004）引理 2.1。本册对 MSC2020 26E10 的一元实分析范围给出所用结论的证明。[Rodino 专著](https://books.google.com/books/about/Linear_Partial_Differential_Operators_In.html?id=rqrsCgAAQBAJ) · [Hörmander 专著](https://link.springer.com/book/10.1007/978-3-642-61497-2) · [Bang 估计的出处](https://doi.org/10.7146/math.scand.a-14449)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
