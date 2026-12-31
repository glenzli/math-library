# 四平方矩阵乘法的真实整数实例
对应[第二十四章配题24.3](../../../books/classical-number-theory/24_four_square_theorem_via_a_four_dimensional_lattice.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十四章)、[Lean模块](FourSquareMatrixExample.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/four-square-matrix-example.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bh-four-square-matrix-example.md)。

原配答将a=(2,1,0,0)、b=(-2,1,1,1)代入实际整数矩阵M(a)，通过Matrix.mulVec确定z=(-5,0,1,3)，输入平方和分别5和7，输出平方和等于乘积35。有限坐标计算经Lean内核核验，并没有独立试凑表示。未宣称一般四平方定理或其几何证明完成。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，两个公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。
