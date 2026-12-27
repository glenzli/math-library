# 《点集拓扑》仿紧并伪紧推出紧致

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 191 章定理 191.4（第 52–56 行）。
原文文件 SHA-256 `f0358d505c33c13754bf68efff7971690f0912823ddb208422c391ae68275733`
与独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48` 及当前稿源逐字一致。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [PseudocompactParacompact.lean](../PseudocompactParacompact.lean)
对应 [稳定锚 h-18dd512fad2af33b](../../../source-anchors/topology-pseudocompact-paracompact/01-pseudocompact-paracompact.md)。
公开定理 `compact_of_pseudocompact_paracompact` 实际证明完全正则仿紧伪紧空间
属于 `CompactSpace`。直接采用 Mathlib 的完全正则性与仿紧性定义，
以及已经发布的 [PseudocompactGDelta.lean](../PseudocompactGDelta.lean)
中的 `Pseudocompact` 定义（模块 SHA-256
`28ab68035156c29db8ae5f6994e46e3658a7dccfa06e447f582842251a04e90e`；
其传递依赖 [GDeltaZeroSet.lean](../GDeltaZeroSet.lean) SHA-256
`18ae48a2d776b784d4600ab6c6c5a97a959ef3f56b54986ff7fbaddfcc09d152`）。
查验 pinned Mathlib 及本库未见相同伪紧仿紧刻画。本次不重新定义已有紧致性、
局部有限性或开覆盖细化。

实际证明教材引用的局部有限开集判据中所需的方向，而不将其当作假设：
私有辅助定理从任何局部有限开集族的无限非空指标中抽出互异自然数指标，
选择各非空开集内的点；完全正则性给出在所选点为零、开集外恒一的连续单位区间函数 g_n。
构造非负函数 (n+1)(1-g_n)，支撑包含于对应开集，故支撑局部有限。
实际使用 Mathlib 的局部有限和连续定理 `continuous_finsum`，并逐点证明
有限支撑与单项不超过非负和；于是该连续和在选定点处至少为 n+1，违背伪紧性。
因此非空成员只有有限多个指标。对任意开覆盖，仿紧性的 `precise_refinement`
提供同指标的局部有限开细化；选择有限个非空细化成员的指标便得到原覆盖有限子覆盖，
最终构造 `CompactSpace X`。证明不需额外 Hausdorff 或非空假设，
并经外部导入的 T35Space 与 Nonempty 原文特例实际编译。
只计定理 191.4 的一个原文对象和一个公开声明；私有关键判据不额外计数，
不声称该判据反向或本章别的定理和习题已形式化。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离项目逐字复制两项已发布只读依赖，真实
`lake build MathLibrary.Topology.PseudocompactParacompact` 通过（1738 jobs）。
实际逐项打印公开与私有声明公理，均只依赖
`propext`、`Classical.choice`、`Quot.sound`，无 `sorry`、`admit` 或人为增加公理。
共享 `verify_sources.py` 验证一个原文对象的双哈希及一个公开 Lean 声明的类型与传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过：本次与只读依赖共三个锚及三个公开声明，
全部匹配、零未知锚、零漂移、真实构建通过。只在临时隔离目录重命名两个依赖锚的文件名，
以免重复章号，锚内容同仓库原件逐字相同。未修改原文、前项成果或共享导出入口。
