# 《点集拓扑》Hausdorff 超空间交集的极限控制

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 184 章命题 184.2（第 37–44 行；环境空间、超空间定义见第 7–10 行）。
原文文件 SHA-256 `81e3bde0802ca4d31f200329385d0ea75bf275b64c7260163c92f76d6ac03610`
与独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48` 及当前稿源精确逐字相同。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [HyperspaceIntersection.lean](../HyperspaceIntersection.lean)
对应 [稳定锚 h-0baec7b9542fcf03](../../../source-anchors/topology-hyperspace-intersection/01-hyperspace-intersection.md)。
直接采用 Mathlib 既有的 `NonemptyCompacts`，它在度量空间上具有真实的
Hausdorff 度量，收敛写成 `Tendsto`。不重复定义紧集、Hausdorff 距离或 Vietoris 拓扑。
查验 pinned Mathlib 与本库，未出现此合并收敛判据的现成结论。

两个公开定理共同实现原文的两项结论。第一条
`mem_inter_of_tendsto_subsequence` 具有原文明确的严格递增指标、两条集序列
及一条共同点序列。严格递增自然数指标趋于无穷，因此经子序列复合之后两组集的极限
仍是原极限。私有辅助定理实际证明联合收敛时的成员关系：假如点极限不在
集合极限中，正规分离给出包含该点和包含闭紧集的互不相交开集，
而点的收敛和上 Vietoris 开邻域判据使这两列最终分居两开集，
与每个对应点属于集合的事实矛盾。分别使用该结果得到交集包含。
第二条 `eventually_disjoint_of_tendsto` 给出实际的自然数阈值 `N`，
此后所有对应交集均为空：正规分离两个不交极限闭集，Vietoris 上开集
确保两条集列最终落入各自的开邻域。此论证不要求整个环境度量空间紧致，
因而严格覆盖原文原环境，还在一般度量空间成立。
不把交集作为非空紧集超空间上的全域连续函数，不声称双向 Hausdorff 极限。
本次计一个教材命题、两个公开声明及一个私有支持定理；
不将既有正规分离或超空间性质另计源对象。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
独立隔离项目真实 `lake build MathLibrary.Topology.HyperspaceIntersection`
通过（1659 jobs）。逐条打印两个公开定理和私有辅助定理的公理，均只依赖
`propext`、`Classical.choice`、`Quot.sound`，无 `sorry`、`admit` 或新公理。
共享 `verify_sources.py` 核对原文双哈希及两条公开声明的类型、传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过，一个锚对象匹配两个公开声明，
零未知锚、零漂移、真实构建通过。未修改原文、其他形式化文件、锚或共享入口。
