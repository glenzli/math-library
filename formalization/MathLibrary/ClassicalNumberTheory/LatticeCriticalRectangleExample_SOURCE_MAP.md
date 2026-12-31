# 平面格临界开闭矩形面积及显式非零格点
对应[第二十三章配题23.5](../../../books/classical-number-theory/23_blichfeldt_minkowski_and_convex_body_lattice_points.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十三章)、[Lean模块](LatticeCriticalRectangleExample.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/lattice-critical-rectangle-example.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-lattice-critical-rectangle-example.md)。

实际列基矩阵[[3,1],[1,2]]的整数生成格与行列式，单位体积绝对行列式五。标准Mathlib实际Lebesgue开闭乘积矩形面积计算均为20=4|det|。整数生成系数(1,−1)给非零向量(2,−1)，实际坐标绝对值二、一，严格属于给定开矩形并属于闭矩形。具体存在性由直接构造，不声称一般开凸体在临界等号必有非零格点，也不将一般Minkowski定理计为完成。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，六公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.LatticeCriticalRectangleExample
python3 verify_sources.py --index source-anchors/book-classical-number-theory/lattice-critical-rectangle-example.jsonl
```
