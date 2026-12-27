# 单调标号的有限批次权重与计数

命题 2.6 对应原文第 77–92 行。练习 2.4 及其题解对应第 133–141 行和题解文件第 156–170 行。章与题解固定在 `32a22174cab00dc9d23eec24a82458d6df21a84c`，已与独审结果树和发布版本核对。原样章快照没有识别出 Math Workspace 原生 `h-*` 锚点，索引以修订、行区间和双 SHA-256 定位，题解保留教材配对标识。[教材第 2 章](../../../../../books/enumerative-algebraic-combinatorics/02_p_partitions_of_small_posets.md) · [对应题解](../../../../../books/enumerative-algebraic-combinatorics/SOLUTIONS.md)

- `partition_polynomial_eq` 在以正批次为变量的多元多项式环中重排有限和。沿线性扩张重新读取每个元素的值，乘积中每个变量的次数保持不变。空清单贡献常数 1。
- `partition_coeff_for_blocks` 接受严格递增的批次号、正块长度与总长度条件。将实际出现次数写成指数并排序得到唯一的非降词。阈值以下的累计重数确定所有换批位置。`blockBoundarySet` 用从零开始的左端点，所以其位置加一就是原文的部分和。
- `partition_polynomial_homogeneous` 验证次数等于元素数。`partition_polynomial_truncate` 验证末变量置零恢复原有限截断，`partition_coeff_stable` 验证旧变量的单项式系数相容。
- `stripDescentEquiv` 逐项减掉此前下降数。`weakListEquivIncreasing` 加上零起位置，将非降词变成严格递增选数。`increasingEquivSubsets` 用递增枚举和取像在严格列与子集之间来回转换。由此得到扩张赋值类的二项式计数、批次不足时的空类及唯一空赋值。

隔离验证使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。6 个 Lean 例证覆盖严格位置、批次不足、空清单和指定系数。另对 24 个至多三元的偏序验证了 488 组标号与批次条件，包括 1,780 个单项式系数和 366 次截断。来源重放涵盖 58 个声明，模块传递公理审计涵盖 187 个内核声明。[Lean 模块](WeightSums.lean) · [来源索引](SOURCE_INDEX.jsonl) · [项目复核说明](../../../../README.md)
