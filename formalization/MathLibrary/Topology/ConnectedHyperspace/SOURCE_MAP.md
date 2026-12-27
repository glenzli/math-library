# 《点集拓扑》连续体超空间的 Lean 对应

来源为已验收的 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c` 中的
`books/point-set-topology/183_compact_hyperspace_connectedness_and_continua.md`，
定理 183.3 及其证明（第 60–68 行）。当前正文的整文件 SHA-256 为
`90fe04a531f4ef9281ac8b8bd60b0cbd5f56293039e8269eb7986e2bbc4c6233`，
与第二轮独立审阅成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
的不可变结果树和当前文件字节完全吻合。详见 [逐对象索引](SOURCE_INDEX.jsonl)。

## 精确语义

定理的三个组成部分全部映射到 [ConnectedHyperspace.lean](../ConnectedHyperspace.lean)。

| 教材组成部分 | 新 Lean 声明 |
| --- | --- |
| 非空紧连通子集族在 Hausdorff 超空间中为闭集 | `isClosed_setOf_connected` |
| Hausdorff 收敛的非空紧连通子集序列之极限连通 | `connected_of_tendsto` |
| 原空间紧时，连续体超空间紧 | `isCompact_setOf_connected` |

`TopologicalSpace.NonemptyCompacts X` 自带非空、紧性和 Hausdorff 度量，
其拓扑与 Vietoris 拓扑相容。闭性证明不依赖原空间紧性，因而前两个声明
在任意度量空间上成立；最后一个精确使用 `CompactSpace X`。
若有非连通元素，则其底集不预连通，可由两个相离闭集覆盖却不包含于任一个。
度量空间正规性给出互不相交的开放邻域；利用 Vietoris 上下子基得到由覆盖
及两个非空交条件组成的开集，该开集包含原元素且不含连通元素。因此补集开放。
其后直接用 Mathlib 闭集极限与紧空间中的闭集紧性结论。
普通连通性未被加强为道路连通或其他几何性质；教材本章其余命题、习题不计入本批。

复用 Mathlib 的 `NonemptyCompacts`、`normal_separation`、
`isPreconnected_iff_subset_of_fully_disjoint_closed`、Vietoris 开集条件、
`IsClosed.mem_of_tendsto` 及超空间紧性实例。未复制它们的实现，
也未找到 Mathlib 或本库中直接给出上述连续体超空间闭性的现成定理。

来源锚：`h-065380f172e36383`，
[锚文稿](../../../source-anchors/topology-connected-hyperspace/01-connected-hyperspace.md)。
一个教材定理，三条具名 Lean 定理；三部分是真实数学对应而非重复计数。

## 验证

Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`），
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。直接
`lake env lean MathLibrary/Topology/ConnectedHyperspace.lean` 检查通过。
隔离副本仅构建目标 `MathLibrary.Topology.ConnectedHyperspace`；
`lake build` 成功（1659 jobs）。隔离副本运行原样 `verify_sources.py --index`
成功复核 1 个原文对象的双哈希和 3 条声明的 Lean 类型及传递公理，
仅 `propext`、`Classical.choice`、`Quot.sound`。
Math Workspace 的隔离 `prepare`、`lean verify`、`lean coverage`、
`lean capture`、目标模块 `lean build` 和 `lean dependencies` 全部成功，
1 个锚点匹配 3 个声明，0 未知锚，0 漂移，1 构建通过，0 未映射边。
本模块尚未登记共享聚合入口；未修改原教材或共享工程配置。
