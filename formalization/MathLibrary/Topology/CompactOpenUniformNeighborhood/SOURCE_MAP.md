# 《点集拓扑》紧集实上确界距离与紧开邻域基

固定教材对象为第165章定理165.1（第13–38行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `f540c718e859b2baa030fb2c5ade48dd22a5a0fc02d5a45767b0b095f33a897a`；
读数定义、性质及完整定理7–38行 SHA-256
`4247b1c4c352266d8c97d198842c1d37bf7572f23ddaee3dac9231e6c6d1f943`；
原定理与证明13–38行 SHA-256
`7d7fe78c769862c7ede606f1a24d8f7f66984c456f572cb244162506e1cdbd1c`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-372fb5916b7bbe72](../../../source-anchors/book-point-set-topology/16501-compact-open-uniform-neighborhood.md)。

## 完整数学语义

[Lean模块](../CompactOpenUniformNeighborhood.lean) 的实际 p_K 定义为
`compactReadout K f g = sSup ((fun x => dist (f x) (g x)) '' K)`。
支持声明验证：空集为0；非空紧集上达到真实最大值；任意点值距离不超过读数；
非负、由逐点上界得读数上界、紧集包含单调性、对称、三角不等式；对紧集，
读数为零当且仅当两个函数在该紧集逐点相等，不声称全局距离分离。
严格正阈值上确界不等式当且仅当所有紧集点的距离严格小于阈值，
复用紧集连续函数极值定理，并单独处理空集。

主定理 `nhds_hasBasis_compactReadout` 直接使用 Mathlib 已有
`Filter.HasBasis.compactConvergenceUniformity` 和
`Metric.uniformity_basis_dist` 得到实际标准紧收敛均匀结构的基，
再由 `nhds_basis_uniformity'` 转为原紧开拓扑真实邻域基，
使用上述严格上确界等价精确改写。因而其结论是原教材所述真正的
`HasBasis (𝓝 f)`，不是额外选取拓扑，也没有要求 X 紧或局部紧。
原文目标非空条件可去掉；若函数空间没有点，邻域论断自然空真。
严格上确界、实际紧集伪距离读数和真实邻域基已完整建立，
未把后续165.2的加权级数或165.3完备性误计。

既有Mathlib直接处理一般紧收敛均匀结构和极值，但未找到全部同式实上确界
读数及其原紧开邻域基的直接声明。仅建立所需桥梁、不重造标准理论。
一个完整编号定理、一个主锚、11公开支持（含1实际定义），12公开声明。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
实际隔离1242 jobs构建通过，无源警告；四外部真实例验证空集、最大值、
原邻域集合任意成员的充要判据及实数连续函数单点读数。verify_sources.py
核验精确源码、源锚、12公开声明真实传递公理，全为标准三公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 全通过，
1匹配/current/build-passed、1锚声明、0未知/漂移。正式页
bookKey=book-point-set-topology、chapter=16501、issueCount=0，
独立结构零错误警告。跨章编号留空不修改旧结构冲突。

仅本地新增四独立工件；不改原教材、共享入口、保护范围或前批，
未提交推送。
