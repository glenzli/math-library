# 《点集拓扑》截断距离级数度量诱导 Fell 拓扑

固定教材对象：第182章命题182.3（第65–69行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
整文件 SHA-256 `75445a085b9051d5673312b55646d2db8e481b74e2f1596162b02bcea71e0721`；命题片段 SHA-256
`7138d753d25caef1085ab947153a1d0d72b113085236573fccb4235c30e1354c`；
包含具体级数公式 (182.3)、度量证明和相容性证明的第57–69行
SHA-256 `d6977ed0c5d63d22e9415fb3d00540c26def2801c3e79595cb546bc3b2d83031`；
包括独立 Fell 定义与前两定理的第7–69行 SHA-256
`0d5055e14744df4a5af8cb23fcea35c9ab53bac74c97bcd850967f9f1527d7ea`。
独立第二轮严格数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）与当前稿源的整文件及上述片段均逐字一致。

[Lean 模块](../FellTruncatedMetric.lean) 对应
[稳定锚 h-daf86625026055f9](../../../source-anchors/topology-fell-truncated-metric/01-fell-truncated-metric.md)。
只读直接/传递依赖先前验收释放的真实代码，均精确固定：
- [FellOnePoint.lean](../FellOnePoint.lean)：SHA-256 `26853cf87fe1c1c2e2f546e8274a09c384e28ca76646415006d52a8c22429219`。
- [FellCompactMetrizable.lean](../FellCompactMetrizable.lean)：SHA-256 `409c84aa5f62c8255ff5b8b2aaa1b357ad02765e1a362c5fecf330123536f132`。
- [KuratowskiLimits.lean](../KuratowskiLimits.lean)：SHA-256 `27090358a2a1287ea56025935ba1acb8927a3464eb3dfd209e7858514d2e3e64`。
- [KuratowskiTruncatedDistance.lean](../KuratowskiTruncatedDistance.lean)：SHA-256 `025d1b4df04c2250095718529aa91f83c854816684af9bc4164b58d321f1448f`。

## 数学内容

已查验 pinned Mathlib 及本库；已有实数上确界、可和几何级数、
Tannery 支配收敛（其证明使用有限前项与统一尾控制）、
度量空间和紧到 Hausdorff 连续双射的同胚定理，均直接复用。
本次明确的截断距离级数及 Fell 拓扑相容证明无现成重复。
本次采用真实独立的 `Fell X`，其已有拓扑实例由命中开集、避开紧集独立生成；
用前批 `truncatedDistance`（空集恒值1而非 Mathlib 未裁剪实距默认0）。
`deviation` 为真实实数上确界：在以 o 为心、自然数 n+1 为半径的闭球上，
两截断距离的实数距离（即绝对差）的上确界。
`fellDistance` 为真实 `tsum`，权重 `(1/2)^(n+1)`，
严格对应原式中 j 从1开始的 `2^(-j)`。

首先逐项验证上确界有界、非空、非负且不超过1，点值不超过上确界，
以及自距零、对称、三角。以可和几何级数控制每一项，从而证明实级数真实可和。
用非负项定理证明每个加权项不超过其总和，再逐项证总距离自距零、对称、三角；
总距离为零时，取足够大的整数半径闭球包含任一点，权重严格正，
因此其截断距离差为零；由闭集零点恢复结论证明两原闭集相等。
构造真实 `MetricSpace (Fell X)`，而非假定有度量或仅得到伪度量。

原独立 Fell 拓扑收敛通过真实生成拓扑的子基判据化为命中及避开条件，复用181.2
得到精确 Kuratowski 序列收敛；定理181.3给出每个紧闭球上一致收敛。
逐一证明每个局部上确界趋零，用几何级数支配 Tannery 定理得真实级数趋零。
前已证明的182.2给出原 Fell 空间紧可度量，因此是序列空间；
恒等映射到实际新构造度量拓扑由此序列连续且连续。
它是双射，且新度量空间为 Hausdorff，因此紧空间到 Hausdorff 空间连续双射的同胚判据
给出两拓扑精确相等。这是源数学的一条等价而不循环的证明路线，无需另外借用
待证的局部度量相容性或把原拓扑定义成新度量的诱导拓扑。
公开定理 `fellDistance_is_compatible_metric` 实际存在一个 `MetricSpace`，
其拓扑字段等于原独立生成 Fell 拓扑，其距离值对所有闭集对恰为计算公式。
外部导入例直接展开实距离为绝对值，检查完整原式，
以及实数空间空闭集与零单点之间度量非零。
本批只计命题182.3一个教材对象、一个公开锚定定理；另外2公开定义、18私有定理与1私有定义。
未重复计数依赖成果；结合前两批定理，182章全部三个编号对象已经独立验收。

## 验收

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.FellTruncatedMetric` 通过（1836 jobs），
真实外部导入例通过；所有22项新声明公理仅依赖
`propext`、`Classical.choice`、`Quot.sound`，无新增公理或占位证明。
共享 `verify_sources.py` 检查一个固定教材对象整文件/片段双哈希、实际稳定锚及
一个公开锚定定理的真实声明及传递公理。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 通过：
与4只读依赖合计5锚5公开锚定声明，零未知、零漂移、全部实际构建通过；
本批增加1新锚1锚定定理。隔离目录依赖锚复制只重命名文件，内容逐字相同。
未改教材、前批成果或共享导出入口。
