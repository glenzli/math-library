# 简单同伦与初等塌缩

一个填满的三角形可以沿一条没有粘住别的三角形的边塌缩，留下另外两边。若这条边还承载着另一张三角形，同样的删除就会破坏单纯复形的面关系。本书把一次合法删除写成可检查的面配对，再用重心坐标构造实现它的连续变形。

## 阅读先修

需熟悉有限集合、凸组合、连续映射和同伦。单纯复形的几何实现、自由面与图的 2-核均在书内定义。第一章给出强形变收缩的显式公式，第二章的图论论证只用简单路径、度数和有限性。

## 正文

1. [沿自由面怎样塌缩一个单形](01_free_faces_and_elementary_collapses.md)从自由余维一面出发，证明一次初等塌缩给出强形变收缩，并讨论由塌缩和扩张生成的简单同伦型。
2. [锥的塌缩与图的 2-核](02_cones_trees_and_two_cores.md)给出有限锥的有序塌缩，证明树的叶塌缩以及图的 2-核的唯一性，并用面数算例检验 Euler 数的作用。

[习题解答](SOLUTIONS.md)

## 后续阅读路线

这两章给出 MSC 57Q10 中简单同伦型的组合入口。后续可先扩展到有限 CW 复形与映射柱，再引入带基链复形和 Whitehead 挠率，研究何时一个既定的同伦等价由初等操作实现。[MSC2020 57Q 分区](https://msc2020.org/MSC_2020.pdf#page=152) · [Cohen，简单同伦理论导言](https://math.uchicago.edu/~shmuel/tom-readings/Cohen%2C%20simple-htpy-thry.pdf#page=7)

本书采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
