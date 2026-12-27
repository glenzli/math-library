# 《点集拓扑》紧度量空间的等距自嵌入

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 170 章命题 170.1（第 13–20 行）。
原文件 SHA-256 `bccf391c467a57192eb5f4d40649b07e2e31482ef13e1a18a562cbeb291f037e`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
的结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`，也与当前稿源逐字一致。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [CompactIsometry.lean](../CompactIsometry.lean) 对应
[稳定锚 h-e58841ee51c1e4d7](../../../source-anchors/topology-compact-isometry/01-compact-isometry.md)。
两公开定理分别完整证明等距自映射的满射性及等距同胚性，直接使用 Mathlib
`Isometry` 和 `IsometryEquiv`，不重新定义基础结构。`IsometryEquiv.toHomeomorph`
是库现有转换，故存在等距等价且逐点等于原函数的结果即给出原映射作为等距同胚。

实质增量为满射性的证明，并不预设原像存在。若存在遗漏点，则像紧而闭；其补提供
一个与像不交的正半径开球。函数迭代保持距离，任何正次迭代值位于像中，故
任意两不同次迭代点的距离有正下界。紧性给出迭代点列的收敛子列；充分靠后的
两个不同项距极限均小于上述正下界的一半，三角不等式产生矛盾。
Mathlib 的等距单射及双射构造用于第二定理。查验现有 pinned Mathlib
与本库未发现紧空间上等距自映射必满射的直接对应结论。
Lean 的陈述甚至无需额外非空假设，因为空空间上的结论平凡成立。
不主张非紧空间的等距自映射满射，也不计本章其余等距群定理和习题。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实模块编译和隔离 `lake build MathLibrary.Topology.CompactIsometry` 成功。
共享 `verify_sources.py` 在隔离项目校验一个原文对象的双哈希及两个公开 Lean
定理的类型和传递公理，只有标准的 `propext`、`Classical.choice`、`Quot.sound`；
无 `sorry`、`admit` 或人为添加公理。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功：一个锚、两个公开声明匹配，
零未知锚、零漂移，一个构建通过。本次只形成独立 Lean 模块及来源对齐资料，
不改变原文或公共导出入口。
