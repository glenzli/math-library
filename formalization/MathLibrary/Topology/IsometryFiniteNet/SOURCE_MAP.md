# 《点集拓扑》紧度量空间等距群的一致距离由有限网控制

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 170 章引理 170.4（第 86–103 行；有限网定义见第 84 行）。
原文件 SHA-256
`bccf391c467a57192eb5f4d40649b07e2e31482ef13e1a18a562cbeb291f037e`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
的结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`，且当前稿源逐字一致。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [IsometryFiniteNet.lean](../IsometryFiniteNet.lean)
对应 [稳定锚 h-9cfb5588a4351a96](../../../source-anchors/topology-isometry-finite-net/01-isometry-finite-net.md)。
直接复用已发布的 [CompactIsometryGroup.lean](../CompactIsometryGroup.lean)
（成果 `math1228-topo-compact-isometry-group-validated`，
SHA-256 `3d1dddf4d721ef2942bca49e67ca39202f980a1d6c187f1842b80cc9eb308ee0`）
中定义并验证了语义一致的 `uniformMetric`，以及证明非空紧定义域上一致距离实际取最大值的
`uniform_dist_attained`；传递依赖 [CompactIsometry.lean](../CompactIsometry.lean)
SHA-256 `65814121f15924d0ab454f8c4bcfa34bc2d83c2192cba51daa29c9958c281aef`。
查验 pinned Mathlib 和本库，未见该有限网误差结论的现成定理；不重新定义等距群或一致度量。

公开定理 `finite_net_uniform_dist` 以非空 `Finset` 和逐点存在距小于 δ 的网点
精确表达教材的有限严格 δ 网，有限最大值使用真实 `Finset.sup'`。
非空域的有限网必非空。左端由现有有界连续函数空间一致距离支配各点距离，
随后取真实有限最大值。右端利用已发布定理实际选择使一致距离取得的点，
再用有限网条件选择距小于 δ 的网点。两个三角不等式、等距保持距离及网点最大值
给出严格上界 2δ+最大值，因而严格蕴含原文所要求的非严格上界。
外部导入例显式选择同一 `uniformMetric`，实际编译证明原文的两项非严格不等式。
此模块不添加全局度量实例，只局部选择已发布的显式度量。也不宣称同一估计
无需等距性即可用于任意同胚。这里只计一个原文引理和一个公开定理、一个局部实例；
不将依赖定理或有限最大值相关 Mathlib 结论重复计数。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离项目逐字复制两个已发布只读依赖，
真实 `lake build MathLibrary.Topology.IsometryFiniteNet` 通过（1884 jobs）。
单独打印公开声明和局部实例公理，均仅依赖
`propext`、`Classical.choice`、`Quot.sound`，无 `sorry`、`admit` 或新增公理。
共享 `verify_sources.py` 验证一个原文对象的双哈希、一个公开声明类型及传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过；隔离项目本次加两项依赖共三个锚六条公开声明，
全部匹配、零未知锚、零漂移、真实构建通过。仅在隔离目录重命名依赖锚文件名以防章号冲突，
内容与仓库原件逐字一致。未修改原文、前批模块或共享导出入口。
