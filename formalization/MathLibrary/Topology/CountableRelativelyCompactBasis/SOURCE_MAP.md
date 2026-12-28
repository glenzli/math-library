# 《点集拓扑》可数相对紧开集基

固定教材对象为第167章引理167.1（第9–11行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `ba258d5531dfd8418c1ac3d6edccc160d9fb306ccf422706ae52e5edc711b5d7`；
设定至引理7–11行
`9a4a62ceea39df0ad77b54f8d62287a9d0e2c93f30a65272614dabbebaa1094f`；
原引理及完整证明9–11行
`ab16c5a08218565f87d71f369a9c0852e357c094a62a00808ad41067c608ff78`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-b91eecc9e044586e](../../../source-anchors/book-point-set-topology/16701-countable-relatively-compact-basis.md)。

## 完整数学语义

[Lean 模块](../CountableRelativelyCompactBasis.lean) 的
`exists_countable_basis` 精确断言存在**同一个**实际可数开集基 B，
每个成员的实际拓扑闭包紧，且对任意点 x 及其任意开邻域 O，
存在 U∈B 使 x∈U⊆closure U⊆O。不假定 X 非空或给它额外指定度量。

证明实际采用教材构造：保留 Mathlib `countableBasis X` 中闭包紧的所有成员，
由原基可数得到该子族可数；任意点开邻域使用既有
`exists_open_between_and_isCompact_closure` 对单点找开集 V，
其闭包紧且含于 O。再使用实际 countableBasis 细化 V 为成员 U，
由闭包单调性及紧集的闭子集紧证明 U 的闭包紧，故确属所选子族，
并满足完整闭包余量。该子族成员全开且具有逐点开邻域细化，直接复用
`isTopologicalBasis_of_isOpen_of_nhds` 得到实际开集基。

已检查 Mathlib 的局部紧正规空间及拓扑基相关声明；可直接复用紧闭包邻域、
闭包收细和基判据，但未找到这一个统一可数相对紧开集基的全部性质的
现成声明。第167.2的标准函数空间第二可数性是另一个结果，不以新引理
重复证明已复用定理。这里只计原编号引理一个完整对象、一个公开锚声明。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
实际隔离896 jobs构建通过；三外部真实 Lean 例检验一般基及局部闭包
性质的提取和实数空间的完整特例。verify_sources.py 核对精确源与锚，
实际重放唯一公开声明的公理，仅标准三公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 全通过，
1匹配、1具名锚声明、1 current/build-passed、0 unknown/drifted。
正式页 bookKey=book-point-set-topology、chapter=16701、issueCount=0；
与已有16702相邻正式页联合投影也零错误警告、两页 issueCount=0。
不回改其他旧页或全局结构冲突。

仅新增独立本地四工件，未改变教材、共享入口、受限范围或前批，
未提交推送。
