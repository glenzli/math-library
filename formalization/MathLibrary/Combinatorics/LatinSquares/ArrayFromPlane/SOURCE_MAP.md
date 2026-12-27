# 从仿射平面构造正交阵列

本模块对应《拉丁方与正交阵列》第 2 章定理 2.4 的逆向证明第 69–73 行。索引固定教材修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的文件与行段 SHA-256。教材快照的 Math Workspace 原生对象锚点数为 0。 [教材原文](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/02_orthogonality_and_orthogonal_arrays.md)

| 教材断言 | Lean 见证 |
| --- | --- |
| 两线相等或不交定义平行等价关系 | `Parallel`、`parallelSetoid` 与商类型 `Direction`。传递性用过线外一点的平行线唯一性。 |
| 每类分割点集，异类的两线恰交于一点 | `unique_line_in_direction` 与 `different_directions_meet`。前者区分点在给定代表线上与线外两种情形，后者用两点决定直线排除两个交点。 |
| 每类有 $n$ 条线，点集有 $n^2$ 个点 | `class_line_count` 由截线上的点与类内直线的双射得到，`point_count` 用点与两个异类线对的双射。两个不同类由非共线三点构造。 |
| 平行类数为 $n+1$ | `other_points_partition` 将基点之外的点按与基点连线的方向分组。`direction_count` 用每组 $n-1$ 个点得到 $n^2-1$ 的分组计数，再用 $n\ge 2$ 消去正因子 $n-1$。 |
| 选取标签后得到 $\operatorname{OA}(n^2,n+1,n,2)$ | `array` 在实际点和类上填写过点直线的标签。`array_is_orthogonal` 由异类线对与点的一一对应取得每个有序符号对。`exists_standard_array` 用已证计数给出相应的有限行号及列号。 |

仿射平面输入沿用 [仿射入射结构](../AffineIncidence/FromArray.lean)，正交阵列的二列双射条件沿用 [阵列定义](../OrthogonalArrays.lean)。
