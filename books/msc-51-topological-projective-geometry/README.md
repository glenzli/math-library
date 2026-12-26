# 拓扑射影几何

两点移动时，它们的射影连线也在移动。只要两点仍然不同，连线可以连续追踪。若两点合到一起，沿不同方向接近会留下不同的极限直线，把经过该点的整束直线带进问题。本书用实射影平面的商拓扑证明这些性质，再将一个点与一条经过它的直线组成的旗看成纤维丛中的点。

先修包括欧氏空间、叉积、商拓扑、紧致性与 Hausdorff 空间。齐次坐标、点线关联和点线对偶的代数基础可先读《仿射与射影几何》的[第二章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/affine-and-projective-geometry/02_projective_points_and_lines.md)和[第四章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/affine-and-projective-geometry/04_projective_duality_in_plane.md)。

## 目录

1. [连线与交点怎样随坐标移动](01_projective_quotients_and_incidence.md)构造点平面与线平面的商拓扑，证明关联闭性及连线、交点的连续性，刻画两点合并时的全部极限连线。
2. [关联旗怎样成为圆周丛中的点](02_incidence_flags_and_local_trivializations.md)给出两种 $\mathbb{RP}^1$ 丛的坐标平凡化，计算重叠图上的变换，并由对偶交换两个投影。

[习题解答](SOLUTIONS.md)

## 后续阅读

前两章完成实线性模型。下一步可以比较不同拓扑射影平面中的直线、点束和旗空间，再讨论连续的关联变换及一般平面何时有坐标模型。Salzmann 等人的 *Compact Projective Planes*（De Gruyter，1995）讨论了更广的紧致射影平面理论。[该书前言](https://pnp.mathematik.uni-stuttgart.de/lexmath/Stroppel/cpp/preface.html)

本册给出 MSC2020 的 51H10（拓扑线性关联结构）实例，并介绍 51H05（拓扑几何一般理论）所用的点线空间与连续性条件。[MSC2020 分类表，第 135 页](https://msc2020.org/MSC_2020.pdf#page=135)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
