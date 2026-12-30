# Farey 间隙的有序分母双射和端点反查

本批对应 [第十五章定理15.1及练习15.5](../../../books/classical-number-theory/15_farey_neighbors_and_stern_brocot_intervals.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十五章)，[Lean模块](FareyGapDenominators.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/farey-gap-denominators.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-q-farey-gap-denominators.md)。

以实际 Farey 既约分数和相邻定义为基础。对有序正分母 q,s 的 Bézout 逆元移动至唯一的 1,…,s 模代表，s=1 同样成立；整数除法构造左分子并证明正范围与单位行列式，使实际两端点既约、属于单位区间与给定阶数，且相邻。反向实际相邻行列式给出分母互素及分母和条件，存在唯一的对应邻对构成所述双射；实际间距为分母积的倒数。配题唯一恢复 F12 的分母 7,9 对应邻对 3/7、4/9，右分子4、左分子3，中间分数的最小既约分母及达到者由真实中项定理推出为16及7/16。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与本地主线 62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a 和当前原文、配答字节一致。Lean 4.29.1、Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。复用上批实际 Farey 前置链，单模块以 warningAsError=true 严格编译；十个公开声明公理复验仅用允许标准公理（定义有空公理集或其子集）。新增两个完整对象，定理、配题各一，无直接标准库复用或部分项。未改公共入口、未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.FareyGapDenominators
python3 verify_sources.py --index source-anchors/book-classical-number-theory/farey-gap-denominators.jsonl
```
