# 《点集拓扑》Čech 完备空间具有完备开覆盖序列

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 187 章定理 187.2（第 24–44 行；完备开覆盖序列与有限交性质定义见第 7–16 行）。
原文文件 SHA-256
`5966625b604ee1f2a3f50d29d4952150c17ede8d7b1d05304b98b56e56152285`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`，与当前稿源逐字一致。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [GDeltaCompleteCovers.lean](../GDeltaCompleteCovers.lean)
对应 [稳定锚 h-11394546a9974ded](../../../source-anchors/topology-gdelta-complete-covers/01-gdelta-complete-covers.md)。
公开定理 `exists_complete_open_covers_of_gdelta_compactification`
直接采用教材中 Čech 完备性的定义见证：实际紧 Hausdorff 空间 K、稠密嵌入 e:X→K、
且 e(X) 为 Gδ 集。此时输出存在完整的完备开覆盖序列；
没有将某个任意紧化的 Gδ 性预先当作成立，也不依赖尚未固定同版本的定理 185.2。
复用已独立验证释放的 [CompleteBallCovers.lean](../CompleteBallCovers.lean)
（成果 `math1228-topo-complete-ball-covers-validated`，
依赖 SHA-256 `9ae8bd99074fd578870a030325580e38a81a503ebf4e35ff7aa5b8ccb3f551ce`）
中忠实的 `CompleteOpenCoverSequence` 定义，精确覆盖有限交性质与每层完整包含。
此处只读取该定义、不重复计算先前定理。查验 pinned Mathlib 与本库，未发现此完备覆盖存在
判据的现成定理；Gδ、稠密嵌入、紧性、滤子与闭包基础事实采用已有实现。

实际构造：用 Gδ 定义取得开集列 G_n 覆盖像为其交。对任意原空间点和层，
用紧 Hausdorff 环境的正则性取得一个闭邻域包含于 G_n，再取其内部，得包含该点的
开集 V 且闭包包含于 G_n。对每层取这些 V 的嵌入原像，证明每项开且覆盖 X。
任取符合完整定义的闭集族，以有限交性质生成非平凡滤子，并经 e 映到紧化，
紧致性给聚点；实际证明聚点属于每个闭族成员像的闭包。
每层完整包含条件逐层把聚点限制在 G_n，故聚点位于所有 G_n 的交即原空间像。
取相应原点，嵌入诱导拓扑给出闭包原像等式，依闭性该点属于原闭族的每个成员，
从而得到完整公共点结论。外部导入例实际使用教材非空假设和显式开集交见证，
验证存在完备覆盖序列。这里仅需给定的一个紧化见证，不证明逆向、紧化选择无关性、
或其他分支的 Čech 完备判据。只计定理 187.2 一个原文对象、一个公开声明。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离项目逐字复制已释放依赖，真实
`lake build MathLibrary.Topology.GDeltaCompleteCovers` 通过（1644 jobs）。
单独打印新公开声明公理，均仅为 `propext`、`Classical.choice`、`Quot.sound`；
无 `sorry`、`admit` 或人为添加公理。
共享 `verify_sources.py` 验证一个原文对象双哈希及一个公开 Lean 声明具体类型与传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过，本次与一项只读依赖共两个锚两个公开声明，
均匹配、零漂移、零未知锚、真实构建通过。只在临时隔离目录重命名依赖锚文件避免章号冲突，
内容与仓库原件逐字一致。未修改原文、前批成果或共享导出入口。
