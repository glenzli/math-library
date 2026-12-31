# 去凸性真实平面格体积反例
对应[第二十三章配题23.4](../../../books/classical-number-theory/23_blichfeldt_minkowski_and_convex_body_lattice_points.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十三章)、[Lean模块](NonconvexLatticeCounterexample.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/nonconvex-lattice-counterexample.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-nonconvex-lattice-counterexample.md)。

原配答四半整数中心区间各长4/5且互不重叠，以真实Lebesgue测度验证其并集16/5，直积十六平方总面积256/25。加入原点小开方形后，实际区域开、有界、中心对称、含原点且Lebesgue面积>4。严格证明所有整数格点仅原点，并以明确两点中点不在区域中证明非凸。未宣称一般凸体定理完成。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，五公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。
