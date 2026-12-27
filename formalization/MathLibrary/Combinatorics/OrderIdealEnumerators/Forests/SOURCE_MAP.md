# 森林根偏序与巡查清单

本模块对应《枚举与代数组合学》第三章定理 3.5 和例 3.6。来源固定在已发布修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`，索引记录整章和各区间的 SHA-256。依赖 [序理想删除与分块](../Deletion.lean) 的已验收树为 `818810ad9d13214f17029b4ca37799c542458127`。[教材第三章](../../../../../books/enumerative-algebraic-combinatorics/03_order_ideal_size_generating.md)

| 原文区间 | Lean 对应 |
| --- | --- |
| 第 60–71 行的树与分支 | `GraphRootedTree` 取真实无向简单图、`IsTree` 证明及指定根。`Ancestry` 以唯一简单根路径的顶点成员关系定义偏序。`unique_child` 用路径的第二个顶点划分所有非根顶点。`subtree` 验证分支诱导图连通且无环，`subtree_ancestry_iff` 证明子树路径序等于原序的限制。 |
| 第 62–73 行的两个递推和边界 | `size_polynomial_forest` 在带分量标记的不交并上分解各树的计数。`size_polynomial_root` 使用根的主上集为全树、主下集为根单点的事实，先应用删除式，再应用非根分块式。`size_polynomial_empty_forest`、`size_polynomial_singleton` 给出空森林和单点树。 |
| 第 86–103 行的七站巡查 | `Patrol.tree` 由指定的六条边构建，`Patrol.root_children` 验证营地的两个孩子。`Patrol.patrol_subtree_polynomials` 在各子树诱导序上枚举有限理想，核实局部系数。`Patrol.a_two_site_choices` 验证 $a$ 下的两种两站选法。`Patrol.patrol_branch_factorization` 与 `Patrol.size_polynomial_patrol` 核实乘积与展开，`Patrol.four_site_allocations`、`Patrol.four_site_patrols` 分别核实 $2,2,1$ 的分支贡献和总数 $5$。 |

七站图还用独立的有限子集枚举核对了各站的根路径、每棵子树的系数和全部五张四站清单。源快照的 Math Workspace 原生锚点数为零，回放使用原区间和整文件的 SHA-256。验证环境为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
