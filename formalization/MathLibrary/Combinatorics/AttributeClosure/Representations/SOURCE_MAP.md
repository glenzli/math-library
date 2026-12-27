# 属性闭包的表格与规则表示

本模块对应《序集与格》第四十章第 7–12 行和第 27 行。索引保留发布修订 `32a22174cab00dc9d23eec24a82458d6df21a84c` 的整章与区段 SHA-256。固定快照的原生 Math Workspace 锚点数为零。[教材第四十章](../../../../../books/ordered-sets-and-lattices/40_attribute_closure_and_lectic_enumeration.md)

| 教材区段 | Lean 对应 |
| --- | --- |
| 第 7–12 行，表格的属性闭包与蕴含有效性 | `supportingRows` 筛出含全部前提的实际对象行。`rowClosure` 取这些行的有限交，`mem_rowClosure` 核对逐属性的归属。`rowClosure_eq_univ_of_no_support` 证明空交为全部属性。`validOnTable_iff` 证明表上有效当且仅当结论属性集包含于前提闭包。 |
| 第 27 行，闭包算子的两种表示 | `fixedRows` 为每个固定点建立一行，`fixedRows_represent` 验证所得算子等于原算子。`canonicalRules` 为每个 $A$ 建立 $A\Rightarrow c(A)$。`canonical_models_iff_isClosed` 证明真实规则模型恰为固定点，`canonical_rules_least_model` 给出包含前提 $A$ 的最小模型 $c(A)$。这一规则族恰有 $2^{|M|}$ 条规则。 |

独立枚举核对了至多三个属性的 278 张互异行表、71 个闭集族和一张含重复行的表。
