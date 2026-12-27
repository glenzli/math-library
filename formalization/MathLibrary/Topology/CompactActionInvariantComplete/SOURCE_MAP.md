# 《点集拓扑》紧群作用相容不变度量保存完备性

固定教材对象：第172章命题172.2（第43–45行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件、独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致，
整文件 SHA-256 `b8e62aca744c6a5f9bbcf4c633cb9de6be19ff61d8655021d61723c12a0a2ebf`。
含原度量公式、前置定理172.1及本命题完整证明的第7–45行 SHA-256
`d098663e016b25f3b9ddb4253be1a6ef603382c65d9df1c4df0491edcf333b37`；
本命题第43–45行 SHA-256 `a03ee4f8c0661323b36847455f660c71e6a270f228844c71b7938dea8553d80f`。

[Lean 模块](../CompactActionInvariantComplete.lean) 对应
[稳定锚 h-fed2659e114cbfe4](../../../source-anchors/topology-compact-action-invariant-complete/01-compact-action-invariant-complete.md)。
唯一只读本库依赖 [CompactActionInvariantMetric.lean](../CompactActionInvariantMetric.lean)
（SHA-256 `1aec2e8d825c4364595b54542fd08a68b83547d44875d777688ac34c5b437cf3`），
它实现定理172.1的实际最大值轨道度量、保留底拓扑和原距离下界。本批逐字复制隔离检验。

## 数学内容

查 pinned Mathlib 与既有本库，已有 Cauchy 序列的度量判据、完备空间上 Cauchy 序列收敛、
度量空间序列完备性判据等，直接复用；未见本实际紧群相容不变度量完备性结果。

第一条公开定理 `cauchySeq_of_invariantMetric`：
假设某序列关于前批实际新度量对应的 UniformSpace 为 Cauchy，
使用 Mathlib 的 Metric.cauchySeq_iff 取每个正 ε 的原新度量 Cauchy 阈值 N。
由前批 `dist_le_invariantMetric` 给真实原距离不大于新距离，
故任意两个 ≥N 的索引的原距离也严格小于 ε。
再应用原度量自身的同一判据，得到对应实际原 UniformSpace 上的 CauchySeq。
这一方向不需要原度量完备。

第二条 `invariantMetric_complete`：
在原度量实际 CompleteSpace 假设下，任取实际新度量的 CauchySeq，
按第一条得到原度量 CauchySeq，再用原完备性选取原拓扑中的极限。
由于已经证明真实新度量底拓扑等于原拓扑，直接用该等式改写
新度量邻域滤子的拓扑，证明原极限也是新度量拓扑中的极限。
从而调用 Metric.complete_of_cauchySeq_tendsto，
证明实际新度量的 UniformSpace 真正 CompleteSpace。
本结果不是仅声称原拓扑存在某完备度量，也没有假设新旧度量诱导相同均匀结构。
原度量、新度量及两种均匀结构均显式区分。
外部3例真实核验：原文假设下存在实际相容完备度量且距离为实际轨道上确界、
新 Cauchy 判据蕴含原 Cauchy、任何实际新 Cauchy 序列在新拓扑有极限。
本证明允许空 X，因而完整覆盖原文非空条件。
本次只计命题172.2一个编号数学对象，两条公开锚定定理，未声称定理172.3完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.CompactActionInvariantComplete` 通过（1881 jobs），
外部3例实际编译；两条新声明传递依赖仅
`propext`、`Classical.choice`、`Quot.sound`，无新增公理、占位证明。
共享 `verify_sources.py` 校验固定原文整文件、片段双哈希、实际锚与真实 Lean 声明和公理；
额外逐字对比独审稿。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 均通过；
2锚7公开锚定声明（含只读前批依赖），零未知、零漂移、真实内核构建通过。
本次仅新增一个锚两条公开定理，不修改原教材、前批或共享入口。
