# 有序几何

一条直线上的三个点决定哪个点在中间。平面中的一条直线则把另一条线段分成可能相交和不相交的两类。这些问题只需要点、直线、介于关系和系数的符号。把实数换成其他有序域之后，三角形仍满足同样的截线规律，线上的有限步长却可能出现不同的行为。

先修包括域与全序、二维线性代数和一元有理函数。实数模型中的仿射直线与重心坐标可参看《仿射与射影几何》的[第一章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/affine-and-projective-geometry/01_affine_lines_and_barycentric_coordinates.md)。本册从任意有序域重新取点，重点是哪些几何顺序可以由符号刻画，以及这种顺序允许怎样的模型。

## 目录

1. [从仿射直线的介于关系读出方向](01_ordered_fields_and_betweenness.md)验证线上的对称、延伸和有限点列的顺序公理，构造有理函数域的终值序。
2. [直线怎样截过三角形](02_half_planes_and_pasch.md)证明半平面分隔与严格 Pasch 性质，并求出直线在碰到顶点或整条边时的截集。

[习题解答](SOLUTIONS.md)

## 后续阅读

现在建立的是坐标有序域给出的模型，涉及 Hilbert 在 1902 年 Townsend 译本 §3 所列的线性顺序公理与平面的 Pasch 公理。下一步可考察抽象关联结构中加入哪些几何条件后才能反向构造标量域，以及射线的阿基米德条件、直线的完备性与全等结构各自承担什么角色。[Hilbert 1902 年 Townsend 译本](https://www.gutenberg.org/files/17384/17384-pdf.pdf#page=10)

本册对应 MSC2020 的 51G05（有序几何、有序关联结构等）。[MSC2020 分类表，第 135 页](https://msc2020.org/MSC_2020.pdf#page=135)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
