# 三平方的模八必要障碍与逐四下降
对应[第二十四章配题24.4](../../../books/classical-number-theory/24_four_square_theorem_via_a_four_dimensional_lattice.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十四章)、[Lean模块](ThreeSquareObstruction.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/three-square-obstruction.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bn-three-square-obstruction.md)。

原配答任意整数平方模8仅0、1、4，三项和不可能模8为7；平方模4等于坐标模2，三平方之和能被4整除即三坐标皆偶。使用真实整数除法建立三坐标除2、平方和除4的等式，对任意自然k,m归纳证明4^k(8m+7)不可表示为三平方和。未声称逆命题。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，三个公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。
