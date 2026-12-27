# 《点集拓扑》非空紧子集超空间的连通性

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 183 章的定理 183.2（第 35–49 行）。
原文件 SHA-256 `90fe04a531f4ef9281ac8b8bd60b0cbd5f56293039e8269eb7986e2bbc4c6233`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
的结果树，也与当前稿源逐字一致。[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [HyperspaceConnectedness.lean](../HyperspaceConnectedness.lean) 证明一个
双向结论 `connectedSpace_nonemptyCompacts_iff`，对应
[稳定锚 h-827923dcad380675](../../../source-anchors/topology-hyperspace-connectedness/01-hyperspace-connectedness.md)。
使用 Mathlib 的 `NonemptyCompacts X` 及其 Hausdorff 度量和 Vietoris 拓扑，
故与非空紧子集及原文度量完全相同。在 Lean 中两个方向实际施证，甚至无需
原空间紧性；所有待逼近集合各自紧且原空间非空即足够。
不把闭包连通性误用为道路连通性。

正向由单点集像连通、基准连通分支对有限并封闭和任意紧集的有限网逼近构成。
其中有限网来自 `IsCompact.finite_cover_balls`，从两向距离界证明
Hausdorff 距离严格小于所需误差；这是本文件实际证明的有限非空紧集族稠密性。
并集映射沿用 Mathlib 的 `NonemptyCompacts.lipschitz_sup`；
证明连通分支包含每个单点、对并封闭、对有限集归纳，从而闭的连通分支由
稠密性覆盖超空间。反向沿用 Vietoris 的包含开集、包含闭集条件；
将非平凡开闭集提升至超空间，利用单点集反映空及全空间。
未重复定义 Mathlib 基础，未发现可直接对应本双向定理的已有声明。
只计该定理；本章其他定理和习题不计入本批。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
精确 Lean 模块编译通过；隔离项目 `lake build MathLibrary.Topology.HyperspaceConnectedness`
成功。共享 `verify_sources.py` 在隔离项目验证一个原文对象的双哈希、
一个公开 Lean 声明的类型及公理；另逐一打印五个私有数学辅助定理及
公开定理的传递公理，均仅 `propext`、`Classical.choice`、`Quot.sound`。
无 `sorry` 或人为添加的公理。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功：一个锚、一个公开声明匹配，
零未知锚、零漂移，一个构建通过。1 个教材对象、1 个公开 Lean 定理、
5 个私有辅助定理。本次仅形成独立模块及来源对齐资料，不改变原文和公共导出入口。
