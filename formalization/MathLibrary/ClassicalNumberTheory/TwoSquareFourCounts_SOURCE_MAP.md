# 四个平方和全体与本原计数及素数指数差异
对应[第二十二章配题22.2](../../../books/classical-number-theory/22_two_square_representation_count_and_primitive_points.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十二章)、[Lean模块](TwoSquareFourCounts.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/two-square-four-counts.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bg-two-square-four-counts.md)。

复用已严格验收的真实整数平方和及本原格点集合与成员充要性，归约视图与原集合定义完全相等，Nodup证明后以内核decide计算实际基数。2、8、225、65的全体/本原计数依次(4,4),(4,0),(12,0),(16,16)。真实因数分解2³、3²·5²、5·13；复用Mathlib一般平方和存在性惰性指数偶判据，利用已验高斯惰性定理证明任意三模四素数整除平方和必整除两坐标；证明四整除平方和必两坐标偶。故总表示允许偶惰性指数与任意次二，但本原须排除公共素因子。未宣称一般精确计数定理已完成。固定教材83557766cc91383beb8d514e1de88083b5494b33原文配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，四公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：
```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.TwoSquareFourCounts
python3 verify_sources.py --index source-anchors/book-classical-number-theory/two-square-four-counts.jsonl
```
