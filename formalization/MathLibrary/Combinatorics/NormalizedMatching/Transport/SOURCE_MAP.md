# 归一匹配与均匀权重

本模块核验《序集与格》第 37 章引理 37.1 的第 18–35 行。固定的 Git 教材修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`，原文与已发布版本和独审结果树逐字一致。该段没有 Math Workspace 原生对象锚点，来源索引使用文件和行段的 SHA-256。 [教材原文](../../../../../books/ordered-sets-and-lattices/37_normalized_matching_and_q_strong_sperner.md)

| 教材结论 | Lean 核验 |
| --- | --- |
| 归一条件与邻点基数 | `neighbors` 取与左侧子集存在一条边的全部右点。`normalized_iff_card` 在左右两侧非空的假设下清除正分母。 |
| 复制图满足 Hall 条件 | `copy_neighborhood` 将复制点子集的邻点写成原邻点与复制标签的乘积。左侧子集包含在其原点的全体副本中，因此 `copy_hall` 得到教材的基数不等式链。`exists_copy_matching` 应用 Mathlib 的 `Finset.all_card_le_biUnion_card_iff_existsInjective'`，再以两侧等基数得到沿边的双射。 |
| 完美匹配给出均匀权重 | `matchedCount` 计算原端点为 $x,y$ 的匹配边数。行计数为 $\lvert R\rvert$，列计数为 $\lvert L\rvert$。`transportOfCopyMatching` 除以 $\lvert L\rvert\lvert R\rvert$，得到非负且在非边为零的权重。 |
| 均匀权重推出归一匹配 | `transport_implies_normalized` 利用非边零权重把求和限于邻点，再借助非负性用这些邻点的完整列和作上界。 |

`normalized_iff_uniform_transport` 将两个方向合在一起，权重可取有理数、实数或任意线性有序域中的元素。 [Lean 模块](UniformTransport.lean)
