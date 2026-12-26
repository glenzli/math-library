# Lie 群胚与局部对称

在实直线上，平移能把一个点送到任意另一点，且给定首尾两点就能找回平移量。若改用伸缩，所有伸缩都固定原点，而同样的首尾点可能对应许多不同的箭头。Lie 群胚把对象、箭头和可复合的箭头分别作为几何对象。它也让我们比较全局作用与局部对称。两个全局变换可能在一片开集上有相同的芽，在开集边缘却留下不同的箭头。

## 阅读先修

需熟悉有限维光滑流形、切空间、微分和有限维逆函数定理。对 Lie 群只需知道乘法、反演及光滑作用的定义。第一章会从逆函数定理推出所需的浸没坐标和纤维积公式。

## 正文

1. [有源有靶的箭头怎样复合](01_arrows_and_fiber_products.md)从对群胚和作用群胚出发，建立可复合对的流形结构，计算轨道、各向同性群和纤维平移。
2. [局部双截面与变换的芽](02_bisections_and_germs.md)证明每支箭头都能延成局部双截面，建立 étale 群胚的芽映射，并用实直线上的一个光滑变换算出非 Hausdorff 的芽群胚。

[习题解答](SOLUTIONS.md)

## 后续阅读路线

这两章构成 MSC 58H05 的对象与局部模型基础。后续拟从单位处的源纤维切空间建立 Lie 代数胚与锚，证明右不变向量场如何给出截面括号，再研究子浸没群胚、局部作用的商以及 Morita 等价的基本例子。

《Poisson 几何》第十、十一章可作为后续专例阅读。两章在一般 Lie 群胚的箭头上加入乘法辛形式，研究它诱导的底空间 Poisson 结构及余切 Lie 群胚的具体构造。[辛群胚与底空间 Poisson 结构](https://github.com/glenzli/math-library/blob/63d98ff430ece275884dfeb1864a32fa397cccb0/books/poisson-geometry/10_symplectic_groupoids_and_base_poisson.md) · [余切群胚与 Lie–Poisson 积分](https://github.com/glenzli/math-library/blob/63d98ff430ece275884dfeb1864a32fa397cccb0/books/poisson-geometry/11_cotangent_groupoids_and_lie_poisson_integration.md)

本书采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
