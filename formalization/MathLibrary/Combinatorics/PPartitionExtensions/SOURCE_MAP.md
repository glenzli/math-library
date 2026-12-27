# 单调标号按线性扩张分解

本批覆盖命题 2.4 的陈述及证明，第 42–57 行。固定教材 Git 修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`。原样快照的 Math Workspace 检查没有识别出原生 `h-*` 锚点，索引以固定修订、原文标题、行区间及两个 SHA-256 定位。[有标号偏序的零件计数](../../../../books/enumerative-algebraic-combinatorics/02_p_partitions_of_small_posets.md)

- `IsPPartition` 对所有偏序严格可比对同时要求批次不降和原标号下降时批次严格增加。`IsExtension` 用双射的逆记录各元素位置。`Fin n` 的顺序与原文从 1 开始的标号顺序相同。
- `stable_order` 用 Mathlib 递增枚举所有互异的字典序键。可比对的键严格增加，所以枚举所得顺序延伸偏序。相邻清单不等式等价于相邻键严格增加，进而推出任意前后位置的键比较。另一个满足同样条件的清单给出相同键集的递增枚举，因此与稳定排序相同。
- `partition_class_equiv` 对应原文由单调标号函数组成的不交并，逆映射取回原函数。`partition_extension_equiv` 把同一个函数按扩张顺序写成批次序列，逆映射在扩张中定位元素后读取对应值。两个等价均含双向逆律。
- `PositiveBatch` 和 `BoundedBatch m` 分别实现无上界和有限上界的原文值域。`empty_poset_unique` 验证空偏序的唯一空函数、空扩张及空序列。`zero_bound_isEmpty` 验证非空偏序在零上界时没有分拆或合格序列。

隔离验证使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。有限例核验反向标号二元链的严格批次要求、稳定排序、单批次不可行及空偏序的零上界。全模块检查了 46 个内核声明的传递公理，来源重放了 30 个声明的签名和公理。[Lean 模块](LinearExtensions.lean) · [来源索引](SOURCE_INDEX.jsonl) · [项目复核说明](../../../README.md)
