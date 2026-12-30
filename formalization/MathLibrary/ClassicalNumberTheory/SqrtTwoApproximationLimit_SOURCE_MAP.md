# 平方根二的归一化逼近误差下极限

本批对应 [第十四章练习14.3](../../../books/classical-number-theory/14_best_irrational_approximations_and_hurwitz_constant.md)、[配答](../../../books/classical-number-theory/SOLUTIONS.md#第十四章)、[Lean 模块](SqrtTwoApproximationLimit.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/sqrt-two-approximation-limit.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-n-sqrt-two-approximation-limit.md)。

实际完全商固定于 √2+1，与实际分母递推合成前一分母比的递推。精确倒数差证明偏移量至少二时非负半轴上的 1/4 压缩，而平方根二减一是递推不动点；几何误差估计给真实比率收敛。完全商公式及压缩给实际渐近分数误差常数趋于 1/(2√2)。对所有充分大正整数分母，使用实际相邻分母夹逼、第二类最佳逼近与真实渐近分数极限给出全域误差下侧；任意大互素分母的渐近分数达到任意邻域。两边的精确量词条件等价于全域下极限为 1/(2√2)。数值比较严格小于前文黄金比例常数 1/√5，不将该常数自身的证明重复计入本题。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，当前工作区与本地主线 62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a 两份原文件字节一致。Lean 4.29.1，Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。复用前三批与三个实际连分数模块的六个未变隔离 olean，单目标以 warningAsError=true 验收；八个公开声明复验仅标准公理。新增一道完整配题，零直接标准库复用或部分项。不改公共入口、不作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SqrtTwoApproximationLimit
python3 verify_sources.py --index source-anchors/book-classical-number-theory/sqrt-two-approximation-limit.jsonl
```
