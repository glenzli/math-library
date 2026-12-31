# 任意维半开单位盒真实体积、格差及平移重数
对应[第二十三章配题23.2](../../../books/classical-number-theory/23_blichfeldt_minkowski_and_convex_body_lattice_points.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十三章)、[Lean模块](HalfOpenUnitCube.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/half-open-unit-cube.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-half-open-unit-cube.md)。

实际任意维ℝ^d半开单位盒及标准整数格，严格验证有界可测、标准Lebesgue体积一与单位矩阵绝对行列式一。两个真实盒内点的整数格差分量严格落在(-1,1)，均为零则两点相等。对每个盒内点的实际整数平移见证集合严格证明恰为零向量单点，并核验真实ncard=1，因此临界等号下不能得到两个不同平移的见证。未将一般Blichfeldt定理宣称完成。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，五公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.HalfOpenUnitCube
python3 verify_sources.py --index source-anchors/book-classical-number-theory/half-open-unit-cube.jsonl
```
