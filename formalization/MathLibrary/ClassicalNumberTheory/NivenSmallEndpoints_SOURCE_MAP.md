# Niven 小阶多项式的精确端点与积分

本批对应 [第十七章配题17.3](../../../books/classical-number-theory/17_irrationality_of_e_and_pi_squared_by_small_integers.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十七章)，[Lean模块](NivenSmallEndpoints.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/niven-small-endpoints.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-ab-niven-small-endpoints.md)。

先在任意真实实端点 c 上建立 n=1,2 的实际多项式、第二和第四导数、交错偶导数和的左右端点值。由次数上界和前批多项式公式证明截断满足微分方程，再使用真实区间正弦积分的边界恒等式。在 c=π 且题设 π²=a/b、b>0 的前提下得到 f₂''(0)=ab、f₂⁽⁴⁾(0)=12b²、F₁(0)=2b、F₂(0)=12b²−ab，以及实际积分 I₁=4b、I₂=24b²−2ab。另核查奇阶导数的端点项乘以真实正弦零值，并给出一般端点平方有理但一阶导数无理的实际 √2 例子。此证明不从反设矛盾消去，也不声称一般 π² 无理性定理已完成。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与当前原文、配答字节一致；本地主线62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6 单模块严格编译，十个公开声明公理复验均仅允许标准公理子集；一项完整配题对象，无部分项。未修改公共入口、未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.NivenSmallEndpoints
python3 verify_sources.py --index source-anchors/book-classical-number-theory/niven-small-endpoints.jsonl
```
