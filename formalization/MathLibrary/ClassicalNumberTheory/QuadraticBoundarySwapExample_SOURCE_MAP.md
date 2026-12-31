# 二元型的保定向交换及约化边界符号
对应[第二十六章配题26.3](../../../books/classical-number-theory/26_positive_binary_quadratic_form_reduction_and_ideal_classes.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十六章)、[Lean模块](QuadraticBoundarySwapExample.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/quadratic-boundary-swap-example.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bv-quadratic-boundary-swap-example.md)。

原配答实际整数坐标交换矩阵[[0,-1],[1,0]] det1，双侧整数逆及真实坐标作用；实数二次式恒等转换(2,1,2)与(2,-1,2)，两型均正定、判别式−15，基本约化不等式均成立，但真实边界a=c必须b≥0，只正号型通过约化条件。实际整数表示集合经整数矩阵及其逆双向见证等价，不能将同一正规等价类算作两个；未宣称D=-15全类数或一般唯一性完成。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，五公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。
