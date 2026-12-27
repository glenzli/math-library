# 下闭集的补集与反向根树

练习 3.4 对应正文第 139–143 行与配对解第 230–240 行。冻结教材修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`。原样章快照未识别出 Math Workspace 原生 `h-*`，来源索引采用固定修订、原文区间与两个 SHA-256，并保留题面和题解的配对标识。[教材第 3 章](../../../../../books/enumerative-algebraic-combinatorics/03_order_ideal_size_generating.md) · [对应题解](../../../../../books/enumerative-algebraic-combinatorics/SOLUTIONS.md)

- `complement_ideal_equiv` 对实际有限下闭集取补。若原序中的较小点在补集中，则更大的点也在补集中，因此补集在反向序中下闭。再取补给出逆映射。`complement_sized_equiv` 把等价限制到大小相互补足的两个类，`size_coeff_order_dual` 得到原题范围内的逐系数等式。
- `size_polynomial_dual_root` 对实际图树的反向路径偏序使用删除恒等式。原根反向后成为最大点，选根就选遍全部顶点。删根后，每点仍属于唯一孩子分支，跨分支仍无比较。`reverse_subtree_iso` 通过原根路径与子树路径的关系核验反向序，所得各块多项式独立相乘。`card_vertices_no_children` 与 `size_polynomial_dual_leaf` 验证零孩子时只有原根，得到 1 加上一次项。

隔离严格编译使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。6 个 Lean 例证涵盖空集补集、次数边界、实际七点树和单点根树。独立枚举检查 24 个小偏序的 111 个补集与 88 个对偶系数，以及 34 棵小根树的 187 个反向递推系数。来源重放含 26 个声明，内核传递公理审计含 34 个声明。[Lean 模块](Complement.lean) · [来源索引](SOURCE_INDEX.jsonl) · [项目复核说明](../../../../README.md)
