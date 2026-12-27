# 《点集拓扑》有限外部分区紧化

固定教材对象：第175章定理175.1（第25–35行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git、独立严格第二轮审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致。
整文件 SHA-256 `f24173cf329fbb2c7ab62f3814e3b1de37e4dbe083766af62a7491952ec1bc34`；
第7–35行原外部分区、邻域基及完整定理 SHA-256 `095a770b868e026eb3dc784fa2ab39fdd632a8fc082cd2de32e44bf7202e226b`；
定理第25–35行 SHA-256 `0f8375605cd767103505902d2cc732294b313c7ae01b9d8e5901dc91ada6b73c`。

[Lean 模块](../FiniteRemainderSectors.lean) 对应
[稳定锚 h-a07ea3966139337e](../../../source-anchors/book-point-set-topology/17501-finite-remainder-sectors.md)。
独立书域页 `book-point-set-topology/17501` 为下一章首对象；未改旧锚。

## 数学内容

固定 Mathlib 和本库未见该实际有限外部分区紧化拓扑定理。
直接复用真实拓扑结构公理、开嵌入、Filter.HasBasis、局部紧性提供含原点内部的紧邻域、
有限并紧性、开覆盖有限子覆盖及 Nat.card_congr。
`IsExteriorPartition` 精确为开性、两两不交、补集紧性及各区不被任何紧集吸收。
`SectorSpace U` 为实际不交和，显式使用新 `sectorTopology`（非 Sum 默认拓扑）。
开集条件为在原空间的逆像开，且每所含新增点有对应分区去某紧集的原点像包含在此开集中。
交开集时对应紧集取二元并；并开集时在每一新增点选择含它的某成员。
给定条件真实满足拓扑结构公理，不预设所求拓扑。
`basic U i K` 为新增点单点与去紧集的本分区原点像之并。

五条公开锚定定理：
1. `old_isOpenEmbedding`：实际原空间连续开单射，因而为开嵌入。
2. `basic_isOpen`：Hausdorff 原空间中紧集闭，所以去紧集的原开区是开集；
   基邻域仅含一个指定新点，真满足新拓扑开集条件。
3. `endpoint_hasBasis`：真实 Filter.HasBasis，精确以所有原紧集为指标。
4. `sector_compactification`：两原点通过原空间分离；两新增点通过互斥原分区分离；
   混合点通过局部紧性选原点含于紧邻域内部，以内部之像和新点去该紧集的基本邻域分离。
   开覆盖对每个新增点选成员及对应紧集，剩余原点只落入紧补核心与
   有限个选中紧集的并中，其连续嵌入像紧，有限子覆盖加上选定成员覆盖全空间。
   每个新增点的每个开邻域包含对应去紧集的原点像，且后者因非相对紧而非空，
   故新增点都在原空间闭包内，实际原空间稠密。
5. `remainder_card`：实际支持映射 `remainderEquiv` 把标签类型双射到确切余部子类型，
   得严格有限基数等式，特别对 Fin r 标签恰为 r。

涵盖原文假设，实际允许原空间紧和空指标，但不额外计数。本次只计定理175.1，
5公开锚定声明和21支持声明（含5私有证明），共26个显式命名声明。
不声称175.2、175.3完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.FiniteRemainderSectors` 通过（1044 jobs），
四外部例通过（实际紧化、原空间开嵌入、具体基邻域、Fin r余部恰r点）。
26个显式命名声明实际公理检查：12无公理，remainderEquiv只有Classical.choice，
另13仅标准三公理。共享 verify_sources.py 校验精确源哈希、实际稳定锚和5公开声明的公理；
额外逐字对比独审稿。Math Workspace 独立 prepare、lean verify/capture/build/coverage/dependencies 均通过；
独立一书域页/一对象/5公开声明，零错误/警告/未知/漂移，BuildPassed，正式页
bookKey=book-point-set-topology、chapter=17501、issueCount=0。
将前批17402页临时投影同书域扫描，确有从17402至17501分组编号间距的 chapter-gap
警告（零错误），不修改旧页或共享配置。自动依赖比较 unavailable，不声称依赖映射验证完成。
未改原教材、旧批、共享入口或配置。
