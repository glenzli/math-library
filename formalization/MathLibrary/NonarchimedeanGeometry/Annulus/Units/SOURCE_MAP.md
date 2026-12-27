# 闭环域线性因子可逆性的 Lean 对应

本批对应修订 `c1fd945e8a87405a2c3e1ccc9fe1d59601e31b3d` 的习题 2.3 与其配对解答。[逐对象索引](SOURCE_INDEX.jsonl)固定题面和解答的行段及 SHA-256。[来源对象](SOURCE_OBJECTS.md)保留两个独立标识及对应关系。

`isUnit_linearFactor_iff` 证明精确可逆范围。`inverse_linearFactor_inner` 与 `inverse_linearFactor_outer` 分别证明原文两条几何级数按商范数收敛到逆元，且其范数分别等于内半径的倒数、标量绝对值的倒数。闭区间内点评价使线性因子为零，给出不可逆性。

隔离合并构建使用 Lean 4.29.1 及 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。本批一个习题锚点与三条 Lean 声明匹配，12 条新增内核声明通过传递公理审计。
