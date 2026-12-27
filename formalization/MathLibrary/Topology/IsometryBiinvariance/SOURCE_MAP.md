# 《点集拓扑》等距群一致度量的双边不变性

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 170 章命题 170.3（第 53–78 行）。
原文文件 SHA-256
`bccf391c467a57192eb5f4d40649b07e2e31482ef13e1a18a562cbeb291f037e`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
的结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`，且当前稿源逐字一致。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [IsometryBiinvariance.lean](../IsometryBiinvariance.lean)
对应 [稳定锚 h-359c49db472c078b](../../../source-anchors/topology-isometry-biinvariance/01-isometry-biinvariance.md)。
直接复用已发布 [CompactIsometryGroup.lean](../CompactIsometryGroup.lean)
（成果 `math1228-topo-compact-isometry-group-validated`，
SHA-256 `3d1dddf4d721ef2942bca49e67ca39202f980a1d6c187f1842b80cc9eb308ee0`）
中精确实现的 `uniformMetric` 和已经证明的逐点距离上确界等式
`uniform_dist_eq_iSup`；传递依赖 [CompactIsometry.lean](../CompactIsometry.lean)
SHA-256 `65814121f15924d0ab454f8c4bcfa34bc2d83c2192cba51daa29c9958c281aef`。
使用 Mathlib 已存在的 `IsometryEquiv` 群结构，群乘法即映射复合。
查验 pinned Mathlib 与本库，没有对该真实一致群度量的三项完整等式现成结论；
本模块不重复实现已存的度量定义或前一模块为连续性给出的 Lipschitz 估计。

三条公开定理共同实现源命题。左乘等式 `uniform_dist_mul_left`
由左乘等距映射保持每一点对之间的距离，上确界逐项相同得到。
右乘等式 `uniform_dist_mul_right` 则由满射性实际证明两组逐点距离值域
作为实数集合相互包含，因此其实数上确界相等；这不错误要求实数是完备格，
也不将一般非满射映射当作满射。
`uniform_dist_inv` 使用上述已证明的左右乘精确等式、群消去和距离对称性，
实际得到取逆也严格保持一致距离。另行外部导入例显式选择相同的
`uniformMetric`，实际编译三种映射皆为 `Isometry`，精确覆盖原文所有三项等式。
该模块仅局部装设已发布度量，不影响其他地方的度量或拓扑。
这里只计一个原文命题、三个公开 Lean 声明及一个局部实例，不将已有结果额外计数。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离项目逐字复制两项已发布只读依赖，真实
`lake build MathLibrary.Topology.IsometryBiinvariance` 通过（1884 jobs）。
逐一打印三个公开声明与局部实例的公理均仅依赖
`propext`、`Classical.choice`、`Quot.sound`；
无 `sorry`、`admit` 或人为增加公理。
共享 `verify_sources.py` 核对一个原文对象的双哈希与三个公开 Lean 声明的具体类型及传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过；本次加两只读依赖共三个锚八个公开声明，
全部匹配、零未知锚、零漂移、真实构建通过。只在临时隔离目录重命名依赖锚文件名
避免章号冲突，内容与仓库原件逐字一致。没有修改原文、已发布模块或共享导出入口。
