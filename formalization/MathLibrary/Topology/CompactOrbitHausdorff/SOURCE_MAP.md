# 《点集拓扑》紧群作用的 Hausdorff 轨道商

固定教材对象：第171章定理171.3（第44–53行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格第二轮独立审核成果
`math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）与当前稿逐字等同。
整文件 SHA-256 `14bb64c5d3ab31e7b350b3f8d014a523e27bc8221603b6a9eab43fd0c3e1a9cb`，
原作用定义至本定理第7–53行 SHA-256 `0a6f9d03090fabb8137850800922447ba41573cea37540f740aca3a998da3cbe`，
完整定理44–53行 SHA-256 `ec15f8bbfae7b94f592082984f92e450d5440015f7423ba6df28d54954f74039`。
[精确来源索引](SOURCE_INDEX.jsonl)；[稳定锚 h-216f5739669c6deb](../../../source-anchors/book-point-set-topology/17103-compact-orbit-hausdorff.md)。

## 数学语义

[Lean 实际模块](../CompactOrbitHausdorff.lean) 直接采用真实 Mathlib 轨道关系、
真实商拓扑的 `Quotient (MulAction.orbitRel G X)`。不新增不必要的 Hausdorff 群自身、
原空间非空、度量、局部紧性或二可数假设。前提比原文略弱，仅需紧、连续作用和空间 Hausdorff。

* `compact_group_proper_action`：真实新增紧群作用适当性桥接。借标准
  `properSMul_iff_continuousSMul_ultrafilter_tendsto_t2`，任一实际输入超滤经群投影
  成为真实紧群上的超滤，`Ultrafilter.le_nhds_lim` 给实际收敛；因此满足条件。
* `compact_group_orbit_t2`：源对象完整结论。上面实际 ProperSMul 提供
  Mathlib 已有 `t2Space_quotient_mulAction_of_properSMul` 的类型实例，直接复用。
  不重复其分离定理。

3个实际外部验收例验证适当性、真实商 T2Space、任意不同商点可用不交开集分离。
第55–59行之后的未编号推论不作此对象覆盖统计。新增1完整源对象、1锚主定理、
1可复用支持定理；真实2声明，不把已有Mathlib实例当新增声明。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。实际隔离1289 jobs 构建成功；
verify_sources.py 精确源码、源锚、2声明实际公理重放，均仅标准三公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 通过，
1 matched/current/build-passed、0 unknown，正式页 bookKey=book-point-set-topology、
chapter=17103、issueCount=0。17102–17103邻接扫描无章内 gap。
依赖比较报告1 unavailable（独立页无另外数学依赖标注），不是内核未通过。
不修改教材、旧批、共享入口或配置，也不触及受限范围。
