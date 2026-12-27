# 序理想的删除递推与分块乘法

本模块对应《枚举与代数组合学》第三章命题 3.2、其系数推论与命题 3.3。来源固定在已发布 Git 修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`。索引记录整章、各原始区间的 SHA-256。教材快照的原生 Math Workspace 锚点数为零。[教材第三章](../../../../books/enumerative-algebraic-combinatorics/03_order_ideal_size_generating.md)

`OrderIdeal P` 由带下闭性证明的 `Finset P` 组成。`size_polynomial` 在 `Polynomial ℕ` 中对每个实际序理想求和，理想 $I$ 贡献 $X^{|I|}$。删去主上集和主下集后，剩余元素的类型分别是 `WithoutUpper p` 和 `WithoutLower p`，其偏序继承自 `P`。

| 原文区间 | Lean 对应 |
| --- | --- |
| 第 26–35 行的单点递推 | `omit_equiv` 限制到主上集之外，逆向把同一个有限子集放回底集。`include_equiv` 限制到主下集之外，逆向重新并入整个主下集。两者都证明操作互为逆。`omit_card` 保持大小，`include_card` 给出恰为主下集大小的差值。`size_polynomial_deletion` 汇合两类单项式。 |
| 第 37–41 行的系数推论 | `size_polynomial_coeff` 将非负次系数识别为相应大小的实际理想数。`size_count_deletion` 验证所有整数索引。负索引的计数为零。非负索引小于移位量时，含 $p$ 的分支贡献零。 |
| 第 48–54 行的分块乘法 | 有限索引集合指定各块。每个点恰属一块，且可比元素一定同块。`block_equiv` 在限制与并集之间给出双射，`block_card` 证明各限制的基数相加得到全局基数。`size_polynomial_blocks` 展开任意有限积。空索引时覆盖条件迫使底集为空，`size_polynomial_empty` 得到空偏序的唯一空理想贡献 $1$。 |

隔离 Lean 验证直接枚举二点链得到 $1+X+X^2$，并从二点反链的全体子集得到 $(1+X)^2$。后一个例子还以两个单点块验证了分块公式。源码及公理重放采用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
