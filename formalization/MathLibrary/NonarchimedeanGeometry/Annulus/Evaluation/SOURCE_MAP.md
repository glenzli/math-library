# 闭环域有界点评价的 Lean 对应

该批对应修订 `c1fd945e8a87405a2c3e1ccc9fe1d59601e31b3d` 的命题 2.3。行段和原文哈希见[逐对象索引](SOURCE_INDEX.jsonl)。[来源对象](SOURCE_OBJECTS.md)记录隔离 Math Workspace 项目的稳定锚点和逐字命题。

`BidiscMonomials` 给出两坐标及稠密有限级数的表达。`BidiscEvaluation` 证明闭双圆盘上系数代入可无条件求和，得到不增范数的代数同态。`AnnulusPoints` 将它下降到主理想商，证明点存在的两个径向不等式、唯一性以及每个有界同态的逐点范数上界。

隔离构建使用 Lean 4.29.1 及 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`，实际核验 1 个来源锚点和 80 条本批内核声明，继承的闭环域模块按已释放结果树验证。命题 2.4、2.5 待继续形式化。公共入口由原维护者集成。
