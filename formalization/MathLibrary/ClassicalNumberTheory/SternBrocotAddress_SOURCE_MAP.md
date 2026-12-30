# Stern–Brocot 有限唯一地址

本批对应 [第十五章定理15.3、练习15.3](../../../books/classical-number-theory/15_farey_neighbors_and_stern_brocot_intervals.md)，[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十五章)，[Lean模块](SternBrocotAddress.lean)，[局部来源索引](../../source-anchors/book-classical-number-theory/stern-brocot-address.jsonl) 与 [稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-s-stern-brocot-address.md)。

定义以实际既约有理数端点、真实中项及布尔地址构成区间与插入节点。证明单位行列式区间内正整数坐标的精确分解及互素性，左右选择、坐标减法；命中时两坐标均为一。未命中时坐标和严格下降，归纳证明有限存在。任意地址的节点严格位于起始区间内，递归到左右不相交的内部证明地址唯一。练习完整核验 5/12 的五步中项及坐标、末区间 2/5 与 3/7、单位行列式、真实插入分母十二，且唯一地址为左、右、右、左。

教材固定于 83557766cc91383beb8d514e1de88083b5494b33，与当前原文、配答字节一致；本地主线 62d4a8d。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6 单模块严格编译，12 个公开声明公理复验一致，均为允许标准公理的子集；2 个完整对象，定理和配题各一，无部分项。未修改公共入口，未作全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SternBrocotAddress
python3 verify_sources.py --index source-anchors/book-classical-number-theory/stern-brocot-address.jsonl
```
