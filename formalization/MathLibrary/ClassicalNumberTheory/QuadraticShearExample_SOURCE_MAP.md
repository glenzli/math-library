# 二元正定型的实际整数基剪切约化
对应[第二十六章配题26.1](../../../books/classical-number-theory/26_positive_binary_quadratic_form_reduction_and_ideal_classes.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十六章)、[Lean模块](QuadraticShearExample.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/quadratic-shear-example.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bu-quadratic-shear-example.md)。

原配答实际整数剪切矩阵[[1,-1],[0,1]] det1，双侧整数逆及坐标作用明确核验。实数二次型替换(x,y)=(u-v,v)恒等化为2u²+2uv+3v²，前后判别式均−20，新型满足约化及边界非负；实际整数表示集合经剪切及其逆的两向见证等价。未宣称一般约化定理或理想类对应完成。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，四公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。
