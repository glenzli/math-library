# 《点集拓扑》完美映射的 Stone–Čech 延拓保留原纤维

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 188 章定理 188.1（第 26–42 行；相关定义与延拓见第 7–24 行）。
该固定 Git 文件的 SHA-256 为
`74172ab40c440e4bb2d770114c5f7a7091a7c94d7ad47b0d6d62a902a9d1b656`；
独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48` 中的同一文件及当前稿源
整文件 SHA-256 均为
`45c0dce61966b62d8153590a99ba014f4bbda5b3d817a461cff5bf828d7fe108`。
两版本唯一差异为无关习题 188.3 的题面添加非空完全正则 Hausdorff 假设；
相关定义、延拓与源定理的全部陈述和证明（第 7–42 行）逐字相同，
SHA-256 `e3ca036264616e029c6ce2f84a36761f7337fe1b2114029c3ddff91d78fdfa1f`。
故固定 Git 来源的数学对象与实际独审对象精确一致，而整文件版本差异不混同。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [PerfectStoneCech.lean](../PerfectStoneCech.lean) 对应
[稳定锚 h-adebb464ec2b8849](../../../source-anchors/topology-perfect-stone-cech/01-perfect-stone-cech.md)。
采用 Mathlib 已有 `IsProperMap`，其等价刻画为连续、闭且每条纤维紧；
原文完美满射是另加满射的特例。直接使用已存在的 Stone–Čech 紧 Hausdorff 空间、
单位映射及连续延拓，定义 `betaMap` 为这个实际延拓，而非额外假定的函数。
查验 pinned Mathlib 和本库没有这一保持精确原纤维的现成定理，
不重复定义这些已有基础概念。

两个公开定理实现原文两项等式。`betaMap_fiber` 证明对每一原目标点 y，
其单位像在延拓下的纤维等于原纤维的单位像。实际由 proper map 紧纤维、
连续单位映射和紧 Hausdorff 目标得到原纤维像闭；若延拓纤维点不在其中，
正规分离整个原纤维像与该点。用闭映射构造目标开邻域 V，使完整逆像落进指定
原纤维开邻域，通过目标 Stone–Čech 单位映射的诱导拓扑把 V 提升到紧化开集，
再用源单位像稠密性和延拓等式产生矛盾。原纤维像包含于延拓纤维由延拓性质直接得到。
`betaMap_preimage_range` 合并逐点等式并应用延拓性质，得到整个原目标像完整逆像
恰为原源像。两项无需额外满射或源单位映射嵌入条件；实际另编译外部导入例，
在原文两边 T35Space、非空及满射条件下同时返回两条等式和两个真实稠密嵌入。
只计定理 188.1 一个原文对象、两个公开 Lean 定理，一个私有支持定理以及一个定义。
不额外计 Mathlib 的既有 Stone–Čech 性质，也不声称后续 Čech 完备性定理已形式化。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离项目真实 `lake build MathLibrary.Topology.PerfectStoneCech`
通过（1735 jobs）。逐一打印该模块四个声明的公理，
均只依赖 `propext`、`Classical.choice`、`Quot.sound`；
无 `sorry`、`admit` 或人为添加公理。
共享 `verify_sources.py` 核对固定 Git 源的双哈希及两条公开声明的具体类型与传递公理；
另行比对独立审核树、当前稿源与固定 Git 的相关行，真实验证逐字一致。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过，一个锚对象匹配两个公开声明，
零未知锚、零漂移、真实构建通过。未修改原文、其他成果或共享导出入口。
