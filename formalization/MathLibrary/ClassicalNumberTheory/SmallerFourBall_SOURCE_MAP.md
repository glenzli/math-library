# 四维缩半径开球的真实体积门槛和整倍数锁定
对应[第二十四章配题24.5](../../../books/classical-number-theory/24_four_square_theorem_via_a_four_dimensional_lattice.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十四章)、[Lean模块](SmallerFourBall.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/smaller-four-ball.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bp-smaller-four-ball.md)。

真实EuclideanSpace ℝ Fin4开球半径平方19p/10，固定Mathlib球体积公式给Lebesgue体积361π²p²/200>3249p²/200>16p²，仅使用π>3和p>0。复用固定Mathlib实际Minkowski定理，在前置给定真实基本域体积p²及格向量平方范数为p的非负整数倍时，推出该开球实际非零格点；正整数倍小于19p/10故恰为p。不冒认一般四维格前置构造完成。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，四公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。
