# 《点集拓扑》紧化比较映射保留原空间与余部

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 185 章引理 185.1（第 19–23 行；相关假设见第 17 行）。
该固定 Git 文件的 SHA-256 为
`fd6292bb9fb1aa5849adfb40969cca2e3da7bcaf68bf9060b622b1e09b55ebab`；
独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48` 中的同一文件及当前稿源
整文件 SHA-256 均为
`c9dc57cad46d7af264c40fedee10e1f50cb1df5c290024f75661be780be26bdf`。
两版本仅在后续定理 185.2 的陈述以及习题 185.3 添加非空性假设。
本次引理、相关假设及全部证明（第 17–23 行）逐字一致，
SHA-256 `e13735036d8c31d3e08fb330d1b05c14f95a72650d76db1ce0ee73d5fbc3ca23`。
固定 Git 源与实际独审的本次数学对象精确一致，整文件版本差异不混同。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [CompactificationComparison.lean](../CompactificationComparison.lean)
对应 [稳定锚 h-fd9ef7b0c6026d8a](../../../source-anchors/topology-compactification-comparison/01-compactification-comparison.md)。
采用 Mathlib 既有的 `IsDenseEmbedding` 表示原空间向两个紧化的嵌入，
即连续、诱导相同源拓扑、单射以及稠密像，比较映射假设是实际连续且满足
每点的复合等式。查验 pinned Mathlib 与本库，没有该比较映射的完整原纤维、原空间和余部
精确关系的现成定理。

四个公开定理共同实现引理中的三项等式，及证明中所用且明确证明的满射性：
`comparison_fiber` 由源紧化 Hausdorff 不交开邻域、目标稠密嵌入诱导拓扑、
源像稠密与比较映射限制关系得出原目标点纤维恰为原源点单点；
`comparison_preimage_range` 合并逐点纤维等式，实际证明原目标嵌入像完整逆像等于
原源嵌入像；`comparison_surjective` 使用真实连续像紧闭、范围包含稠密子空间，
证明比较映射满射；`comparison_remainder` 使用该满射性及完整原空间逆像等式，
证明整个源余部像恰等于目标余部。实际外部导入示例在原文双方紧 Hausdorff 假设下
组合上述四项结论。每条定理仅采用实际所需条件，例如逐点纤维不需要紧性。
这里没有假定比较映射一定存在，未证明后续 Čech 完备性刻画或其他章节。
只计引理 185.1 一个原文对象及四条公开 Lean 定理，不重复计数。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离项目真实 `lake build MathLibrary.Topology.CompactificationComparison`
通过（897 jobs）。四个公开声明分别打印公理，均只依赖
`propext`、`Classical.choice`、`Quot.sound`；无 `sorry`、`admit` 或人为添加公理。
共享 `verify_sources.py` 核对固定 Git 原文件双哈希及四条公开声明具体类型与传递公理；
额外将独立审核树、当前稿源、固定 Git 中本引理及所需假设段逐字比对，验证真实一致性。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过，一个锚对象匹配四个公开声明，
零未知锚、零漂移、真实构建通过。未修改原文、其他成果或共享导出入口。
