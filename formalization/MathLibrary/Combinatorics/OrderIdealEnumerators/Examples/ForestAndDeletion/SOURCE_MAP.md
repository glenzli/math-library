# 两棵树的森林和五点偏序的删点计算

练习 3.1、3.2 对应正文第 117–121、123–127 行与题解第 184–201、203–216 行。冻结教材修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`。Math Workspace 在原样章快照中未识别出原生 `h-*` 锚点，索引采用固定修订、教材标识、原文区间和整文件及区间的 SHA-256。[教材第 3 章](../../../../../../books/enumerative-algebraic-combinatorics/03_order_ideal_size_generating.md) · [对应题解](../../../../../../books/enumerative-algebraic-combinatorics/SOLUTIONS.md)

- 练习 3.1 中，`firstTree` 和 `secondTree` 是原题两套真实边集得到的有根图树。`first_tree_children`、`first_branch_a_vertices` 和 `first_branch_b_vertices` 从实际根路径识别分支，根递推计算分支与两棵树的多项式。`worked_forest_polynomial` 用分量乘积分解验证全部九个系数。`worked_forest_four_convolution` 核验第一树的四、三、二点理想数 6、4、2 相加得到 12。
- 练习 3.2 中，`FivePoint.lt_iff_generated` 把真实严格顺序与题面的四条生成边的传递闭包对齐。删去主上集后余下单点和二点链，删去主下集后余下两个不可比点。`omitted_p_polynomial` 和 `included_p_polynomial` 计算实际按是否含 p 分组的多项式，`five_point_polynomial` 给出总式。`five_point_not_forest_root_order` 在实际森林序上利用分量根的最小性排除两个不可比极小前驱的共同后继。

隔离严格编译使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。6 个 Lean 例证核验四点系数、两类理想、最高次系数和具体比较。独立枚举检查 356 个有限子集，复核了两棵树、实际森林、两个删点类及五点偏序的全部系数。来源重放含 52 个声明，内核传递公理审计含 135 个声明。[Lean 模块](WorkedForests.lean) · [来源索引](SOURCE_INDEX.jsonl) · [项目复核说明](../../../../../README.md)
