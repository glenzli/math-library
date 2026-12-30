# D=13普通平方范数方程的最小正负解及实际周期

对应[第二十章配题20.3](../../../books/classical-number-theory/20_pell_equations_and_positive_quadratic_units.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第二十章)、[Lean模块](PellThirteen.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/pell-thirteen.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bb-pell-thirteen.md)。

真实根十三约化状态(3,4,1),(1,3,1),(2,3,1),(1,4,1),(3,1,6)，第六返回且此前未返回。实际部分商流周期五，末项6不出现在前四位置，因此最小。实际渐近分数连续分子分母用Mathlib真实递推计算出第四对(18,5)，分数确为18/5。负一方程分母1至4对应四个严格相邻整数平方间隙，故最小负一为(18,5)。实际平方单位得到(649,180)范数一。若正一解v<180，与最小负一单位相除的新整数对(65v−18u,5u−18v)具有范数负一且第二坐标严格介于0和5之间；第一坐标取绝对值后仍非零，违反负一最小性。因而正一最小为(649,180)，原配答全结论均验证。

固定教材83557766cc91383beb8d514e1de88083b5494b33与现原文、配答一致；固定Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6，单模块严格编译，五公开声明独立公理复验仅标准公理。未修改公共入口、未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PellThirteen
python3 verify_sources.py --index source-anchors/book-classical-number-theory/pell-thirteen.jsonl
```
