# Singer 三维坐标模型的线性入射

本组件对应教材第二章第 73 行，固定源修订为 `60824fdc9169614e9c27d38686b90b4f7387a47f`。索引保存这一行与整文件的原字节 SHA-256。这里以一维子空间为点、二维子空间为线，入射关系为包含。第 69–71 行的迹核平移与二维子空间对应另有证据。[教材第二章](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/02_singer_difference_sets_from_trace.md)

| 原文对象 | Lean 对应 |
| --- | --- |
| 两个不同点张成唯一一条线 | `distinct_lines_span_unique_plane` 证明上确界的维数为二，并证明它是唯一包含这两个一维子空间的二维子空间。 |
| 两条不同线恰交于一点 | `distinct_planes_intersect_in_line` 保留三维底空间假设，证明两个不同二维子空间的下确界恰一维。 |
| 四个指定方向任取三个都不共线 | `coordinate_quadrangle_vectors` 依次为三个基向量及其和。维数与单射声明确认四个方向是一维且两两不同。`coordinate_quadrangle_any_three_independent` 对每个三索引单射证明线性无关。`coordinate_quadrangle_no_three_in_plane` 验证这三条方向无法同时包含在一个二维子空间内。 |
| 每条线上有 `q + 1` 个点 | `projective_points_on_subspace_equiv` 把二维子空间内的射影点对应到实际入射的环境一维子空间。`projective_line_point_count` 对有限基域直接使用 Mathlib 的二维射影基数公式。 |

两个不同一维子空间的交严格小于任一者，故维数为零。两个不同二维子空间的和严格大于任一者且至多三维，故其交的维数为一。两处都复用 Mathlib 的和交维数公式。四向量的证明把任取三个向量的系数延拓为四个系数，在遗漏位置补零。按原基展开后，三个基坐标分别给出相应系数加上第四个系数为零。利用那个零系数可知所有系数为零。

教材快照含零个原生 `h-*` 锚点，隔离 Math Workspace 的配置项目数为零。来源对应按 Git 修订、原文标题、双哈希与 Lean 签名复核。验证使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。[复核流程](../../../../README.md)
