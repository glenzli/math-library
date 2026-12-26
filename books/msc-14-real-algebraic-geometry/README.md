# 实代数几何

从一个平面曲线中截出一支，或把带辅助变量的方程投影到参数平面时，不等式会进入答案。本书从这样的构造出发，研究实多项式的零点、符号和投影之间的联系。

先修包括一元多项式的因式定理、二次方程、实数的序、介值定理以及欧氏空间的初等拓扑。这里的多项式允许任意实系数。若想了解实闭域中的量词消去和统一选点，可读《模型论》的[第二十五章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/model-theory/25_real_closed_fields_and_ordered_witness_transfer.md)和[第二十六章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/model-theory/26_semialgebraic_line_fibers_and_definable_choice.md)。

## 目录

1. [多项式的符号怎样截出一条曲线分支](01_polynomial_signs_and_semialgebraic_sets.md)证明有限符号分解与实直线上的半代数集分类，并用参数化判定尖点分支并非实代数集。
2. [投影怎样保留二次方程的退化纤维](02_quadratic_fibers_and_projection.md)消去二次方程的实根和指定符号的根，计算射线与圆相交的完整参数区域。

[习题解答](SOLUTIONS.md)

## 后续阅读

前两章证明的投影判据适用于单个二次以下的方程，纤维变量可跑遍实直线，也可限制在正或非负半直线上。下一步是用一元实根隔离和符号表同时处理多个条件，再把根的次序随参数变化的情形组织成平面分解。由此可以进一步讨论平面曲线的局部分支，以及 Nash 函数在光滑半代数对象中的用法。

第二章末引用一般半代数投影定理，并用它说明多项式映射的像为何保持半代数性。前面的符号分解、尖点分支和二次纤维判据均在书内证明。一般投影见 Michel Coste 的 *An Introduction to O-minimal Geometry*（1999 年 11 月讲义，§1.2 第 4 条）。[讲义原件](https://perso.univ-rennes1.fr/michel.coste/polyens/OMIN.pdf#page=8)

本册前两章对应 MSC2020 的 14P05（实代数集）与 14P10（半代数集及相关空间）。[MSC2020 分类表，第 39 页](https://msc2020.org/MSC_2020.pdf#page=39)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
