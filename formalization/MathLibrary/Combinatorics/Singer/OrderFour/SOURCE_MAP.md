# 四元基域的 Singer 平面计数

本模块对应《循环差集与对称区组设计》第二章习题 2.5 及其题解。来源固定在 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`。局部索引保留原文件及原区间的 SHA-256、`ch02-ex05` 与 `ch02-ex05-answer`。隔离 Math Workspace 的 Lean 项目数和原生 `h-*` 锚点数均为零。[习题第 103–107 行](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/02_singer_difference_sets_from_trace.md) · [题解第 78–82 行](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/SOLUTIONS.md)

| 原文断言 | Lean 对应 |
| --- | --- |
| 四元基域及三次扩张 | `Base` 为 `GaloisField 2 2`，`Cubic` 为 `FiniteField.Extension Base 2 3`。`base_card`、`cubic_degree` 和 `cubic_card` 核对 4、3 和 64。 |
| Singer 参数为 $(21,5,1)$ | `singer_parameters` 计算底域标量商的基数，并证明实际迹零支撑有五个点、每个非零差恰有一种有序表示。`cyclic_singer_parameters` 选取扩域单位生成元，把该支撑标记在 $\mathbb{Z}/21\mathbb{Z}$ 中。 |
| 每点恰在五条线上，每条线含五点 | `two_dimensional_iff_developed_line` 识别迹零区组与二维子空间，点的入射由非零代表是否属于该子空间给出。`exercise_2_5` 以实际平移构成的区组族给出两个五元计数。 |
| 固定线以外的二十条线按交点计数 | `exercise_2_5` 证明其他线与固定线的交集恰有一个点，且固定线上每点恰有四条其他线经过。`otherLinesByIntersection` 把各交点纤维的不交并对应到其他线，正向映射忘掉交点，逆向映射选择唯一交点。由此得到 $5\cdot 4=20$，并核对总线数减一。 |

迹零支撑与循环标签复用 [Singer 构造](../Construction/SingerDifferenceSet.lean)，二维子空间的识别复用 [迹核平移](../TraceHyperplanes/Incidence.lean)，点度与区组交数复用 [差集发展](../../DifferenceSets/Development.lean)。
