# 《点集拓扑》完备开覆盖序列蕴含 Čech 完备

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 187 章定理 187.3（第 50–74 行；完备开覆盖序列定义见第 7–16 行）。
原文文件 SHA-256
`5966625b604ee1f2a3f50d29d4952150c17ede8d7b1d05304b98b56e56152285`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
的结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`，与当前稿源逐字一致。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [CompleteCoversGDelta.lean](../CompleteCoversGDelta.lean)
对应 [稳定锚 h-f704f54231987764](../../../source-anchors/topology-complete-covers-gdelta/01-complete-covers-gdelta.md)。
采用已独立核验释放的 [CompleteBallCovers.lean](../CompleteBallCovers.lean)
（成果 `math1228-topo-complete-ball-covers-validated`，模块 SHA-256
`9ae8bd99074fd578870a030325580e38a81a503ebf4e35ff7aa5b8ccb3f551ce`）
中 `CompleteOpenCoverSequence` 的精确定义：每层开覆盖，闭集族具有有限交性质，
每层存在完整包含于覆盖成员的闭族成员，进而整个闭族交非空。
查验 pinned Mathlib 与本库没有该完备覆盖推出紧化 Gδ 的现成定理；
稠密嵌入、滤子、紧 Hausdorff 正则性、Gδ 和闭包等基础设施均采用已有实现。

第一公开定理 `isGdelta_range_of_complete_open_covers` 给出任意实际稠密嵌入到
紧 Hausdorff 空间之像的 Gδ 性，完整实现原文主要证明。实际定义每层 G_n 为符合原像
完整包含条件的开集之并，利用每层开覆盖和嵌入诱导拓扑证明像包含于交。
任取交点 z，以所有含 z 的环境开邻域的原像闭包构造闭族；
稠密性使邻域原像滤子非平凡，各闭族成员均属于该滤子，从而任意有限子族交非空。
每层利用正则性取相应小开邻域，保证其闭包仍包含于原开集，
再用连续性给出的闭包原像包含公式验证每层完整包含条件。
完备覆盖序列得到原空间公共点 x，若其嵌入像不等于 z，则 Hausdorff 分离的开邻域
产生闭族中的成员排除 x，矛盾。因此每个交点确在原空间像中。
第二公开定理 `stoneCech_isGdelta_of_complete_open_covers` 直接取 Mathlib 已有 StoneCech
紧 Hausdorff 空间及 T35Space 的实际稠密嵌入，得到 Čech 完备性定义要求的见证。
未假定也未另外证明第 185 章紧化选择无关的命题。
外部导入例验证非空完备度量空间：复用前批已证明的小球完备开覆盖序列，
结合本定理实际得到 Stone–Čech 稠密嵌入与其 Gδ 像同时成立；
此验证不额外计教材对象。这里只计原文定理 187.3 一个源对象及两个公开 Lean 定理，
不把先前定理重新计入。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
逐字复制已释放依赖到隔离项目，
真实 `lake build MathLibrary.Topology.CompleteCoversGDelta` 编译通过（1736 jobs）。
分别打印两个新公开声明的公理，均仅为
`propext`、`Classical.choice`、`Quot.sound`；无 `sorry`、`admit` 或人为新增公理。
共享 `verify_sources.py` 核对一个实际原文对象的双哈希及两条公开 Lean 声明具体类型和传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过；本次与一项只读依赖共两个锚、三个公开声明，
全部匹配、零未知锚、零漂移、真实构建通过。仅在临时隔离目录重命名依赖锚文件，
内容与仓库原件逐字一致。没有修改原文、前批成果或共享导出入口。
