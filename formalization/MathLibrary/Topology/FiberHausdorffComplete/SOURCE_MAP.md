# 《点集拓扑》开完美映射的同一纤维度量完备性

固定教材对象：定理156.2（31–41行），连同直接未编号推论43行。
固定 Git `9619e946769a296c10806867a75ce91b94ef6b4c`、独立严格第二轮审核
`math1227-audit-point-set-topology-second-pass-145-156-done`（结果树
`f47ebc6afd3283557042c4420dadd6a3e1cfe339`）及当前整页字节完全一致。
整页 SHA-256 `224fcc8893a42c75164b63107921596321e6095ba1f59efbcd24e836f3de0068`；
原定理31–41行 SHA-256 `a1d684885d0cb8a5cb278b3d3950af2d6e3e41df77d8564aabc6c4431063d5a3`；
含直接推论31–43行 SHA-256 `13d942a2ffa43988c8c1d091df859c858450adccf7fbba7e0c92072606e272f2`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定源锚 h-126dfe24aff5b5f6](../../../source-anchors/book-point-set-topology/15602-fiber-hausdorff-complete.md)。
实际前批156.1 [模块](../FiberHausdorffMetric.lean)
SHA-256 `e0ec107b68c8170779c0fa07488697cf77499e6c26f2c67a8c7c1d4265d85329`，独立证明所需纤维嵌入，
不读取或依赖此前修改的155章源路径；本次固定依赖逐字一致并实际构建。

## 实际数学对象

在源度量完全且原文五条映射条件（连续、闭、开、满射、每条纤维紧）下，
[模块](../FiberHausdorffComplete.lean) 证明实际同一纤维 Hausdorff 真度量
完全，并非另选一个未与纤维距离对齐的完全度量。

- `fiber_range_closed`：任意真实非空紧纤维序列 K_n 收敛于实际非空紧集 A，
  取 a∈A。由于 K_n 紧非空，已有 Mathlib 最短距离点定理给真实 a_n∈K_n，
  `dist a a_n = infDist a K_n ≤ dist A K_n`。此估计强于原文误差1/n；
  因真实 Hausdorff 距离趋零，a_n→a。
  源映射连续使底点 b_n=f(a_n)→f(a)；前批真实纤维嵌入的连续性使
  K_n→F_(f(a))。真实度量空间极限唯一，A=F_(f(a))。
  由序列闭与闭集等价，纤维映射的实际值域闭。
  此一结论不要求源完全，精确使用其原度量。
- `fiber_isometry`：前批定义的同一实际 `fiberMetric` 与实际纤维映射
  满足真正 `Isometry`，由实际 metric 拉回距离定义。
- `fiberMetric_complete`：源完全时，Mathlib 的标准非空紧集空间
  `NonemptyCompacts E` 具有完全 Hausdorff 度量。上述真实闭值域完全，
  真实等距映射的 UniformInducing 完备性等价返回原同一 fiberMetric uniformity。
- `exists_complete_compatible_fiberMetric`：对原五条件给实在 MetricSpace B，
  证明其原拓扑相等、该同一 uniformity 的 CompleteSpace 及精确 Hausdorff 距离。
- `polish_of_openPerfect`：若源又可分，连续满射（DenseRange）传可分，
  该同一完全相容度量令底原拓扑 Polish。只是直接未编号推论，不增加源对象计数。

复用 Mathlib 标准最短距离点、Hausdorff距离估计、完整 hyperspace、序列闭、
等距/完备性及可分/Polish 基础设施，不另造相同标准结果。
未计156.3或155章对象。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1693 jobs 实际构建通过，无源警告；5外部实际语义例全部编译：
真实闭值域、原五条件+源完全的完整准确结论、同一度量中任Cauchy序列实际趋向、
同一度量真实等距及完全性、原底拓扑Polish。
5公开（4锚定、1支持）声明实际标准三公理回放。
来源索引1完整对象5声明真实回放。
含前批15601的实际书域投影15601–02结构零错误和警告，
两页issueCount均0；2 matched/current/BuildPassed，10锚定声明，0unknown。
本次仅新增1对象、4锚定+1支持声明，不修改前批。
独立四本地新路径，无提交推送，不修改共享入口、旧保护范围或旧冲突。
