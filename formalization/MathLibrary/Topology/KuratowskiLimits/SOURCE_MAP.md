# 《点集拓扑》Kuratowski 收敛与开集命中、紧集避开

来源固定可移植 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 181 章命题 181.2（第 45–52 行；上下极限定义第 7–17 行）。
固定文件 SHA-256 `0b3845b53215395a4c6a314e5661728d6a86e2ec036fd1c5697127099d05f97f`。
当前稿源逐字匹配独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-181-192-done` 的结果树
`314cbb61b2d7756a73bc06d8ae7ada57fd819e48`（全文件 SHA-256
`736bc1e7931dc6832797d7d0d484de7973164ed5d08a37b94c24cec0af3f0a54`）。
固定版本与已审当前版只有第 41 行例子中“固定位置的邻域”被澄清为“固定的有界邻域”
这一处差异。已比较整文件行序，命题 181.2 及上下极限定义的全部字节完全相同。
因此不把这两个不同的整文件哈希说成一致。[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [KuratowskiLimits.lean](../KuratowskiLimits.lean) 对应
[稳定锚 h-24be4a09be180180](../../../source-anchors/topology-kuratowski-limits/01-kuratowski-limits.md)。
`upperLimit`、`lowerLimit`、`KuratowskiConverges` 分别逐定义表达开邻域与
无穷多个集合相交、最终相交及两集合极限都等于目标集。Mathlib 的 `Filter.atTop`
上 `Frequently`、`Eventually` 精确表达原文量词，“真度量空间”用 `ProperSpace`。
查验已有 pinned Mathlib、本库未发现相同的 Kuratowski 命中避开定理。

公开定理 `kuratowski_iff_hit_miss` 的两个方向与两个条件完整。在正向，
开集命中由下极限定义直接推出；紧集与上极限不交时，其每点都有最终不相交的
开邻域，以紧性选有限子覆盖，并统一有限多个最终条件。这避免另行假设序列紧
或先证明命题 181.1。反向由开集条件得到目标集包含于下极限；对目标集外的任一点，
目标集的闭性给出与之不交的正半径闭球，真度量保证闭球紧，避开条件于是排除该点
属于上极限。再使用“下极限包含于上极限”得到等号。这个证明不需序列中每个集合
都闭，比原命题稍强；目标集仍闭，任一集合允许为空。仅计命题 181.2，不计
相邻命题 181.1、定理 181.3 或习题；三个支持定义、两个私有辅助定理不作为额外教材对象。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实 Lean 模块编译及隔离 `lake build MathLibrary.Topology.KuratowskiLimits` 成功。
共享 `verify_sources.py` 在隔离项目核验一个固定来源对象的双哈希及一个公开 Lean
定理的类型与传递公理；另逐一打印三个定义、两个私有辅助定理及公开定理的公理。
均仅使用 `propext`、`Classical.choice`、`Quot.sound`，无 `sorry`、`admit`
或人为添加公理。当前稿及已审树的命题、定义字节由另外的精确比对核验。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功：一个锚、一个公开声明匹配、零未知锚、
零漂移，一个构建通过。依赖查询成功；没有把工具的锚点检查当作数学语义证明。
本次只形成独立 Lean 模块及来源对齐资料，不改变原文或公共导出入口。
