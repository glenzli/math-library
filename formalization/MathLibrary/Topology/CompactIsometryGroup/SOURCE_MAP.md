# 《点集拓扑》紧度量空间等距群的紧致性

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 170 章定理 170.2（第 33–47 行；等距群与一致度量定义见第 26–31 行）。
原文件 SHA-256 `bccf391c467a57192eb5f4d40649b07e2e31482ef13e1a18a562cbeb291f037e`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
的结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`，也与当前稿源逐字一致。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [CompactIsometryGroup.lean](../CompactIsometryGroup.lean) 对应
[稳定锚 h-d70dcfeb9e92a91f](../../../source-anchors/topology-compact-isometry-group/01-compact-isometry-group.md)。
直接复用 Mathlib 等距等价 `X ≃ᵢ X` 的群结构。定义 `toBounded` 将等距等价
送入紧域上的有界连续函数空间；标准一致度量沿单射诱导为显式 `uniformMetric`。
这一度量仅作为本模块的局部实例，不改变全库的类型类实例环境；其他模块可通过
`letI := uniformMetric X` 明确选用。公开定理 `uniform_dist_eq_iSup` 证明距离等于
逐点距离上确界，`uniform_dist_attained` 证明非空紧定义域上确界取得，因而精确
对应教材的最大距离公式。`compact_isometry_group` 断言该度量下紧性与拓扑群性质。

沿用已经发布的 [CompactIsometry.lean](../CompactIsometry.lean) 中命题 170.1
`exists_isometryEquiv_of_isometry`（模块 SHA-256
`65814121f15924d0ab454f8c4bcfa34bc2d83c2192cba51daa29c9958c281aef`，
成果 `math1228-topo-compact-isometry-validated`）。等距群的函数像确为所有保持点对
距离的有界连续自映射，满射性不作额外假设。该像可表示为连续求值给出的闭条件之交，
因此闭；等距映射族实际满足等度连续性。利用 Mathlib 紧域、紧值域的
Arzelà–Ascoli 定理取得紧像，再由等距嵌入反映到等距群。
不依赖尚未形式化的一般同胚群拓扑；实际证明自然群乘法关于积的最大度量
为 2-Lipschitz，求逆为 1-Lipschitz，因此构造乘法连续和取逆连续的证据，
得到 `IsTopologicalGroup`。只计定理 170.2；不计命题 170.3 的完整双边不变性、
其他命题或习题。三个公开定理、十个私有数学辅助定理、两个定义和一个局部度量
实例不等于多个教材对象。未见 Mathlib 中现成的这一等距群紧度量拓扑结构；
其已有群、函数一致度量和 Ascoli 定理均直接复用。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
精确复制已发布的前一模块为只读依赖，真实 Lean 编译及隔离
`lake build MathLibrary.Topology.CompactIsometryGroup` 成功。
共享 `verify_sources.py` 在隔离项目校验一个原文对象的双哈希与三个公开 Lean
定理的类型及传递公理。另逐一打印全部 16 个声明的公理，均只有标准
`propext`、`Classical.choice`、`Quot.sound`。无 `sorry`、`admit` 或人为添加公理。
另在独立 Lean 调用中显式选择一致度量，核对紧拓扑群定理及距离取得可调用。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功。因实际复用命题 170.1，隔离项目有两个锚、
五个公开声明，其中一个锚和两个声明来自前一证明，本次新增一个锚和三个声明。
两锚均匹配、零未知锚、零漂移、两个构建通过；依赖查询成功。
仅在隔离目录中将前一锚的副本文件名调整为另一章号，避免扫描重复，
其内容与原件及锚 ID 均不变。本次只形成独立 Lean 模块及来源对齐资料，
不改变原文、共享导出入口或前一模块。
