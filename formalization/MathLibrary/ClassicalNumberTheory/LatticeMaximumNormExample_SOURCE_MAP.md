# 平面格余体积、真实最小最大坐标范数及临界闭正方形
对应[第二十三章配题23.1](../../../books/classical-number-theory/23_blichfeldt_minkowski_and_convex_body_lattice_points.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十三章)、[Lean模块](LatticeMaximumNormExample.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/lattice-maximum-norm-example.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-lattice-maximum-norm-example.md)。

实际列基矩阵与整数生成坐标(2m+n,3n)严格一致，Mathlib行列式计算得余体积绝对值6。真实二维整数生成格的每个非零向量最大坐标范数至少2，生成系数(1,0)达到2。标准Lebesgue闭正方形体积定理核验半侧长sqrt6的实际面积4|det|=24；sqrt6>2，真实非零格点位于该闭方形之内。因此束缚数值sqrt6严格弱于真实最小2，精确对应教材例题的比较。未将一般Blichfeldt或Minkowski定理宣称已形式化。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，七公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.LatticeMaximumNormExample
python3 verify_sources.py --index source-anchors/book-classical-number-theory/lattice-maximum-norm-example.jsonl
```
