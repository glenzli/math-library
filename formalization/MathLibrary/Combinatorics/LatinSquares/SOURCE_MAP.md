# 拉丁方与正交阵列的 Lean 来源

教材固定在 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`。索引保存命题 2.1 和 2.2 的原文标题、行区间、整文件 SHA-256 与区间 SHA-256。[教材第二章](../../../../books/msc-05-latin-squares-and-orthogonal-arrays/02_orthogonality_and_orthogonal_arrays.md)

| 原文对象 | Lean 对应 |
| --- | --- |
| 命题 2.1，阵列与拉丁方互换 | `array_of_squares_is_orthogonal_iff` 核对按格子排好的阵列。`address_equiv` 由任意原行顺序中的两个地址列构造行到格子的双射。`squares_of_array_are_mutually_orthogonal` 给出逆向的拉丁方族。`array_of_squares_of_array` 和 `squares_of_array_of_squares` 验证逐项还原。`orthogonal_array_reindex_rows_iff` 验证行重排的等价性。 |
| 命题 2.2，列数上界及等号情形 | `orthogonal_array_column_bound` 给出 `k ≤ n + 1`，并在 `k = n + 1` 时对每对不同行证明存在唯一同值列。`mutually_orthogonal_card_le` 推出拉丁方族大小至多为 `n - 1`。 |

命题 2.1 中，由 `S × S` 标记格子和规范化的行，由 `Sum Bool I` 标记两列地址与 `I` 所标记的各个方。取有限类型时，两类基数由 `Fintype.card_prod`、`Fintype.card_sum` 和 `Fintype.card_bool` 分别化为 `n²` 与 `m + 2`。构造对空指标类型同样成立，对应 `m = 0`。每个符号列的固定行和固定列映射各自是双射。两个不同符号列的配对双射对应正交性。

命题 2.2 保留 `n ≥ 2` 和 `k ≥ 2` 的假设。先由任意两个不同列的配对双射得到行数 `n²`。固定基准行后，由另一列建立同值非基准行与 `n - 1` 个符号的双射。把各列的匹配行作为带列号的对象计数。忘去列号给出到全体非基准行的单射。取等号时，有限等势使该单射满射，故每行归于唯一一列。

在固定教材快照中，原生 `h-*` 锚点数为零。隔离 Math Workspace 检查报告零个配置项目和锚点。源码对应由原文标题、Git 修订、两级哈希与声明签名复核。该模块使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`，复核时把模块的私有编译目录放在 `LEAN_PATH` 首位。[复核流程](../../../README.md)
