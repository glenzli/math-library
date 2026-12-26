# 仿射平面的多项式自同构

沿着一族平行直线移动点，移量可以是另一坐标的多项式。这样的剪切有显式逆，但把若干次剪切与坐标交换交替施行，最终的多项式次数就可能迅速增长。本书从代入和形式导数出发，研究这些可逆变换怎样组成仿射平面上的自同构。

先修包括域上的多项式环、总次数与齐次部分、二维矩阵和复合映射。关于从坐标环读出仿射态射，可参看《仿射群概形》的[第一章](https://github.com/glenzli/math-library/blob/30e67305af06bad276e334e89dfead9a3ecbdbea/books/msc-14-affine-group-schemes/01_points_functors_and_hopf_algebras.md)。

## 目录

1. [多项式变换怎样在坐标环上求逆](01_polynomial_inverses_and_jacobians.md)建立代入与逆的判据，验证仿射变换和三角剪切的可逆性，证明 Jacobian 的单位条件并计算其正特征反例。
2. [交替剪切怎样改变次数](02_alternating_shears_and_degree_growth.md)求出一族交替三角变换的最高齐次项、复合与逆的次数，并定位 Jung–van der Kulk 的一般生成及正规形定理。

[习题解答](SOLUTIONS.md)

## 后续阅读

前两章证明显式逆、Jacobian 的必要条件和指定交替式的次数递推。理解任意平面自同构怎样约化为仿射与三角因子，需要进一步研究 Jung–van der Kulk 定理的证明及合并自由积的正规形。第二章给出这一结果的精确表述与文献。

本册的主分类为 MSC2020 的 14R10（仿射空间及其自同构等）。第一章的 Jacobian 条件也引出 14R15 的问题表述。[MSC2020 分类表，第 40 页](https://msc2020.org/MSC_2020.pdf#page=40)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
