# 《点集拓扑》原显式紧开级数度量的完备性

固定教材对象为第165章定理165.3（第78–86行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `f540c718e859b2baa030fb2c5ade48dd22a5a0fc02d5a45767b0b095f33a897a`；
前置紧穷竭设定和两个定理44–86行 SHA-256
`92c7d32dcfc580b1c027fdbb34149d54cbac44eb02322e7c0d656b56e5131210`；
原定理与证明78–86行 SHA-256
`5e83dca28a2745cf5a2f4269ee5be520762bd7d3f8707e65ef3d6b8e216a0816`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-f62ab2b2560c746d](../../../source-anchors/book-point-set-topology/16503-compact-open-series-completeness.md)。

## 完整数学语义

[Lean 模块](../CompactOpenSeriesCompleteness.lean) 直接复用已严格验收的
[165.1真实紧集上确界距离](../CompactOpenUniformNeighborhood.lean)
SHA-256 `d411c170cbd74c4d3bacd52dd947478960c61781e3c671ef607b9cecd1904c84`，
[165.2原指定级数度量](../CompactOpenSeriesMetric.lean)
SHA-256 `067103db34c0596430c59ecf0e97881342122f8f2bd66086e505081fc9c195c4`。
两个实际模块及其原书域稳定页在隔离项目中逐字匹配并一并构建。

给局部紧 X、真实紧穷竭 K 和完全度量目标 Y：

1. `cauchySeq_compactReadout` 对**指定同一** `seriesMetric K` 的
   实际 CauchySeq，利用165.2证明的单项定量下控制，得到每个实际紧集 L
   的 p_L 真正 Cauchy 阈值，含所有嵌在穷竭某层中的紧集。
2. `cauchySeq_of_seriesMetric` 用 Mathlib 实际紧收敛均匀结构的 entourage
   基把上述逐紧集控制迁移为标准
   `ContinuousMap.compactConvergenceUniformSpace` 的实际 CauchySeq。
   这里两个 UniformSpace 显式分离，不把拓扑相等误作均匀结构相等。
3. 标准 Mathlib 已有完全 Y、compactly coherent 源（局部紧蕴含）的紧收敛
   函数空间完备性，给真实连续映射极限；用原指定级数度量的原紧开拓扑
   相等转移收敛，调用 `Metric.complete_of_cauchySeq_tendsto`，
   得到 `seriesMetric_complete` 的
   `@CompleteSpace C(X,Y) (seriesMetric K).toUniformSpace`。
   不是仅证明可完备度量化、也不是选另一个与紧开拓扑相容的完全度量。

原教材的逐紧集 Cauchy 及局部连续极限拼接数学内容在标准已有紧收敛
完备性中直接复用，只证明原显式级数度量与其之间所需的实际迁移。
原非空、Hausdorff、σ紧条件在已给真实紧穷竭后非必要，
本证明保留局部紧与完全目标；不加强假设。

1完整编号对象、2公开锚证明、1公开支持，共3公开声明，不重复旧结论。
至此第165章三个编号定理全部真实完整覆盖。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
实际隔离1798 jobs构建通过，无源警告；四外部真实例验证同一个MetricSpace
同时有指定级数公式、原拓扑等式及真实完备性，任一实际 CauchySeq 收敛，
逐任意紧集一致 Cauchy 及 C(ℝ,ℝ) 指定度量完备。
verify_sources.py 精确核验源码、锚、3公开声明传递公理，均仅标准三公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 全通过；
3匹配/current/build-passed、5锚声明（含2实际依赖）、0未知/漂移；
实际正式书域16501–16503联合结构零错误警告，各页issueCount=0。
不改旧依赖、共享入口或其他结构冲突。

仅独立本地四工件，未提交推送。
