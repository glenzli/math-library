# 《点集拓扑》开完美映射的纤维 Hausdorff 度量

固定教材对象：定理156.1（16–25行）。
固定 Git `9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核
`math1227-audit-point-set-topology-second-pass-145-156-done`（结果树
`f47ebc6afd3283557042c4420dadd6a3e1cfe339`）及当前整页字节完全一致。
整页 SHA-256 `224fcc8893a42c75164b63107921596321e6095ba1f59efbcd24e836f3de0068`；
原条件和双有向 Hausdorff 距离定义7–14行 SHA-256 `3aec3cbcb9da2fb27c4ac2d2d24eff5c6de854378e8d45d153b1a7a0b1cc7e59`；
定理与证明16–25行 SHA-256 `8a777b8f00a00a5b4171b527216531bce86bb72754ce1f0241c0dff7af183686`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定源锚 h-fd3764e2d8aac795](../../../source-anchors/book-point-set-topology/15601-fiber-hausdorff-metric.md)。

## 完整实际数学对象

设 `E` 是度量空间、`B` 是具有原拓扑的任意空间，
`f : E → B` 连续、闭、开、满射且每条纤维紧。
Mathlib 的 `IsProperMap f` 等价连续、闭且紧纤维；另外保留满射与开映射，
不增设底 Hausdorff 或预先可度量化的假设。

[真实 Lean 模块](../FiberHausdorffMetric.lean)：

- `fiber f hp hs b` 是标准 `NonemptyCompacts E` 对象，
  载集准确为 f⁻¹{b}；紧性由 perfect map，非空由满射。
  两个相等纤维拥有同一实际点，由该点像得两个底点相等。
- `fiber_embedding`：上 Vietoris 子基原像 W_U =
  (f(E∖U))ᶜ，由 f 闭且 U 开得开；下子基原像 f(U)，由 f 开得开。
  非空紧集空间实际有限开基证明连续性。反向，任意底开集 W
  恰为上开集 {K | K⊆f⁻¹(W)} 的实际纤维映射原像。
  由此真拓扑诱导等式和注入组成真实 `IsEmbedding`。
  自行从原条件证明所需结论，不读取或依赖155章变更稿。
- `fiberMetric` 是真正 `MetricSpace B`，
  直接沿上述嵌入拉回 Mathlib 非空紧集的标准 Hausdorff 真度量。
  `fiberMetric_dist` 的距离精确等于原两个逆像单点集合的 Hausdorff 距离。
- `fiberMetric_sup_formula` 精确恢复教材(156.1)采用的双有向上确界：
  max { sup (infDist x F_c : x∈F_b), sup (infDist y F_b : y∈F_c) }。
  原纤维紧、非空保证有限 HausdorffEDist；
  两个真实实数上确界族非空且有界，利用已有双侧标准距离不等式证明双方相等。
- `fiberMetric_topology` 证明新增度量诱导的拓扑**恰为**底原拓扑；
  `exists_compatible_fiberMetric` 在原文五条件直接给出真实度量存在及精确距离。

不另造 Mathlib 已有 Hausdorff 度量或 Vietoris 拓扑。
未声称完成定理156.2（完备性）或156.3（紧等距群作用）。
未计155章对象，也未读取上一章修订路径。

## 验收

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1659 jobs 实际构建通过无警告；5个外部实际语义例通过：
原五条件完整存在结论、真实 fiber 映射 Isometry、零距严格等点、
恒等映射的单点纤维距离等于原距离、实际双实数sSup公式。
8公开声明（6锚定、2支持）及4私有辅助全部真实标准三公理回放。
独立正式书域 `book-point-set-topology/15601` 结构零错误警告、issueCount0；
Math Workspace 1 matched/current/BuildPassed、6锚定声明、0 unknown；
来源索引1完整对象8声明真实回放。
纯抽象拓扑，仅新增独立四本地文件，不修改旧路径或共享入口，
不 commit/push。
