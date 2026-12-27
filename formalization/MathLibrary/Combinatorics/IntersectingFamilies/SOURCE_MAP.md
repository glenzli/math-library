# 相交族与位移法的 Lean 来源

教材固定在 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`。引理 2.2 的陈述和证明位于第二章第 24–26 行。索引保存原文件与该区间的字节 SHA-256。[教材第二章](../../../../books/msc-05-intersecting-families-and-shifting/02_star_uniqueness_and_reverse_shifting.md)

| Lean 声明 | 教材对应 |
| --- | --- |
| `disjointness_graph` | 顶点是底集 `Ω` 中所有基数为 `r` 的有限子集。邻接当且仅当两集合不交。`0 < r` 保证每个顶点所代表的子集非空，因此不交邻接无自环。 |
| `disjointness_graph_connected` | `Fintype.card Ω` 对应底集大小 `m`。`0 < r` 与 `2 * r + 1 ≤ Fintype.card Ω` 分别是原文的 `r ≥ 1` 与 `m ≥ 2r + 1`。`Connected` 包含顶点存在及任意一对顶点可达。 |

一个顶点可从整个底集中选出。对于并集大小至多为 `r + 1` 的两顶点，证明从并集的补集选出共同的 `r` 元不交邻居。对任意两顶点，依次移除当前集合中不属于目标的元素并插入缺失的目标元素。每次置换让当前集合与目标的差集基数减一，故可用强归纳连接所有顶点。

Mathlib 修订为 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。本模块使用它的简单图可达关系、有限集基数及子集选取定理。已核对 Mathlib 的 `Finset.erdos_ko_rado` 签名，它提供标准相交族上界。`SOURCE_INDEX.jsonl` 的覆盖范围为引理 2.2。反位移、极值等号分类和练习 2.3 的完整结论待另行形式化。该练习及解答的原标识为 `ch02-ex03` 和 `ch02-ex03-answer`。

固定教材快照含零个原生 `h-*` 锚点。隔离 Math Workspace 检查报告零个项目和零个锚点。教材对应由原文标题、Git 修订、两级哈希和声明签名复核。本地验证使用 Lean 4.29.1。私有编译目录放在 `LEAN_PATH` 首位时，来源索引从教材 Git 字节与新模块的声明重放核对。[复核流程](../../../README.md)
