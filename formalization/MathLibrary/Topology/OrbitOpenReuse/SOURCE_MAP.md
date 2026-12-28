# 《点集拓扑》一般连续群作用轨道商开放：Mathlib 直接复用

固定教材对象：第171章命题171.1（第22–24行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格第二轮独立审核成果
`math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）和当前稿整文件逐字一致。
整文件 SHA-256 `14bb64c5d3ab31e7b350b3f8d014a523e27bc8221603b6a9eab43fd0c3e1a9cb`，
作用及饱和公式到命题第7–24行 SHA-256 `4a5bf3c9033528d6bf3f48f891aff556f69a2f0e391ddd37f74024e1b75fb8b1`，
完整命题22–24行 SHA-256 `f110d0d9f2eb2c08d88cb14c624a2b8be35c5aef581051bbd040b96336351342`。
[精确来源索引](SOURCE_INDEX.jsonl)；[稳定锚 h-42d27efb8c94cb1d](../../../source-anchors/book-point-set-topology/17101-orbit-open-reuse.md)。

## 标准直接复用

[匿名 Lean 模块](../OrbitOpenReuse.lean) 使用真实
`Quotient (MulAction.orbitRel G X)` 及其实际商拓扑：

1. 原命题完整直接覆盖：`isOpenMap_quotient_mk'_mul` 证明真实轨道商映射开。
2. 更强的标准 `MulAction.isOpenQuotientMap_quotientMk` 实际给开商映射。
3. `MulAction.quotient_preimage_image_eq_union_mul` 实际给原文饱和式。
4. 对任给开集，其真实商像开，由同一标准定理直接给出。

只有每个群元素作用连续的要求，不假设群赋拓扑、紧、Hausdorff，也无非空限制。
此前171.2验证的是紧群作用的开完美轨道商，此对象精确覆盖不需紧性的独立原命题。
索引 status=mathlib，1完整编号对象直接复用、0新增命名声明，不重造同义定理。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。实际隔离1022 jobs构建通过，
四匿名语义验收例实际编译；verify_sources.py 精确源码、源锚、三个已有标准声明
真实公理重放均仅标准三公理。Math Workspace prepare/lean verify/capture/build/coverage/
dependencies 正常，正式页 bookKey=book-point-set-topology、chapter=17101、issueCount=0。
17101–17104联合结构扫描零错误警告。没有本地命名锚声明，coverage如实列无本地
具名Lean锚，按Mathlib来源索引计复用而非本地BuildPassed。

至此171章四个编号对象全部单独覆盖：171.1、171.2直接Mathlib复用；
171.3、171.4新增完整项目证明。后接非编号推论不计。只保留本地验证成果；
未修改教材、前批、共享入口或保护范围，未提交推送。
