# 仿射群概形

把行列式可逆的矩阵放在任意交换代数上，会同时得到许多群。群概形把这些群连同换系数时的映射组织成一个对象。方程的幂零信息也保留在这个对象中，因此域值点相同的两个对象可能有不同的坐标环和群律。

先修包括交换环与代数、商环和局部化、张量积的泛性质、矩阵行列式及范畴中自然变换的定义。一般仿射概形的基本事实在第一章列为外部输入。关于域上一般 Hopf 代数的公理和例子，可参看《Hopf 代数》的[第一章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/hopf-algebra-theory/01_introduction_to_hopf_algebra_theory.md)。

## 目录

1. [群律如何写进坐标环](01_points_functors_and_hopf_algebras.md)从任意交换代数上的点出发，构造仿射群概形与交换 Hopf 代数的对应，并算出加法群、乘法群与一般线性群的坐标公式。
2. [群概形的核与非约化纤维](02_kernels_base_change_and_infinitesimal_points.md)把概形核写成增广理想生成的商，证明核与任意基变换相容，比较单位根群与常值群中的幂零点。

[习题解答](SOLUTIONS.md)

## 后续阅读

这两章处理仿射群概形的运算和核。后续可以从有限群概形的表示与余作用出发，研究对角化群对应的分次、群作用的商以及商何时可表。《层论》的[第二十五章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/sheaf-theory/25_root_stack_picard_and_weight_zero_descent.md)给出一个已有应用，其中单位根群作为根栈的稳定子出现，表示中的权控制线丛的下降。

本册对应 MSC2020 的 14L15（群概形），并以一般线性群和它的闭子群给出 14L17 的仿射代数群入口。[MSC2020 分类表，第 38 页](https://msc2020.org/MSC_2020.pdf#page=38)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
