# 局部环上的射影几何

两个射影点的坐标若只差一个平方为零的量，约化到域以后便可能成为同一点。原来的两个点仍然可区分，而且会同时落在多条直线上。本册在交换对偶数环上把点、线和邻近关系写成可计算的齐次坐标，并从模幂零理想的约化读出相邻与非相邻情形的差别。

先修包括域上射影平面的齐次坐标、交换环的单位与理想、行列式及二维线性代数。可先读《仿射与射影几何》的[第二章](https://github.com/glenzli/math-library/blob/be7a4444c4a6a83aed3e98e295687dd8ae78b1ad/books/affine-and-projective-geometry/02_projective_points_and_lines.md)，以及《仿射群概形》[第一章](https://github.com/glenzli/math-library/blob/be7a4444c4a6a83aed3e98e295687dd8ae78b1ad/books/msc-14-affine-group-schemes/01_points_functors_and_hopf_algebras.md)的对偶数示例。

## 目录

1. [从单位坐标到邻近纤维](01_dual_numbers_projective_charts.md)构造点和线的单位归一化图，证明约化纤维的二维坐标和关联条件的一阶公式。
2. [哪些点对仍然只有一条连线](02_neighbor_pairs_and_projective_incidence.md)用单位二阶子式证明非邻近点的唯一连线，刻画邻近点的全部共线线束，给出对偶与有限域计数。

[习题解答](SOLUTIONS.md)

## 后续阅读

前两章处理 $k[\varepsilon]/(\varepsilon^2)$ 给出的 Hjelmslev 射影平面例子。接下来可以比较更长的链环产生的多层邻近关系，讨论不同约化层次上的点线关联与几何自同构。有关邻近公理和环模型的用语，参见 Dirk Keppens 与 Hendrik Van Maldeghem（2009），*Embeddings of Projective Klingenberg Planes in the Projective Space PG(5, K)*，§2，定义 2.1–2.2。[论文](https://emis.de/ft/11395#page=3)

本册对应 MSC2020 的 51C05（环几何，包括 Hjelmslev 几何）。[MSC2020 分类表，第 134 页](https://msc2020.org/MSC_2020.pdf#page=134)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
