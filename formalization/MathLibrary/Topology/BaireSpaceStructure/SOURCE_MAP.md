# 《点集拓扑》标准 Baire 空间的结构

固定教材对象为第162章命题162.1（第9–13行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `f1ee7bc112222fe480a266573c8e8907cbbc900a1bdc7ac20617db966df6dc1d`；
原度量设定及完整命题7–13行 SHA-256
`d57117e7c18fa609fb0fd079cf367860fd6b34adbb8f3f30edcde6119e42a4d6`；
原命题与证明9–13行 SHA-256
`c52c3405cca26cb4b97b7ac12289173ef86fbd2fcc596a94575fb58edae0a8b9`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-e95f365b8df9f7d1](../../../source-anchors/book-point-set-topology/16201-baire-space-structure.md)。

## 完整数学语义

[Lean模块](../BaireSpaceStructure.lean) 对实际自然数离散拓扑可数积
`ℕ → ℕ` 作原命题的严格形式化。不是把一般的 Baire 类别性质误当此数学空间。

* Mathlib 既有 `PiNat.metricSpaceNatNat` 给真正从0编号首异坐标距离。
  教材从1编号，因此 `baireDist` 明确为这个既有距离的一半。
  `baireMetric` 用真实 MetricSpace.ofDistTopology 构成教材的相容度量，
  `baireMetric_exact` 验证非相等点的实际距离为
  `(1/2)^(PiNat.firstDiff x y + 1)`（相等时标准度量自距为0），
  `baireMetric_ultrametric` 直接复用已有非Archimedean三角关系并保持精确比例。
* `baireMetric_complete` 通过真实 Cauchy 序列阈值的比例转换回标准完全积
  均匀结构，得到原教材的同一个指定相容度量真正 CompleteSpace。
  不另选无关的完备度量；原积拓扑及度量原拓扑定义性相同。
  可分性直接复用标准可数积可分实例，非空用全零序列。
* `clopen_cylinder` 实际验证有限前缀柱的闭与开，
  `cylinder_clopen_basis` 使用已有真实柱集拓扑基，得到真正开闭拓扑基（零维）。
* `no_compact_neighborhood` 对任意点及实际邻域 K，若 K 紧，
  其含某一有限前缀柱集。用 `Function.update` 在下一未限制坐标自由赋值，
  证明 K 的真实连续坐标投影像正好是整个自然数空间。
  紧像应紧，但离散空间紧集有限；整个自然数无限，矛盾。
  此精确无紧邻域断言并非仅证明全空间非紧。

主定理 `baire_space_properties` 合并真实非空、相容完全、可分、开闭基
和任意点无紧邻域；标准现有PiNat度量/柱基/离散紧性理论直接使用，
只实现确切从1编号比例和不存在紧邻域及所需性质组合。
1个完整编号对象、1主锚、8公开支持（含2定义），9公开声明。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
实际隔离1678 jobs构建通过，无源警告；四外部实义例校验实际度量相容完全、
超度量三角条件、任意实际柱集不紧、从第一坐标不同时的精确距离1/2。
verify_sources.py 核验精确源码及锚、9公开声明真实传递公理，全部仅标准三公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 通过，
1匹配/current/build-passed、1锚声明、0未知/漂移。
正式书域16201实际 bookKey=book-point-set-topology、chapter=16201、
issueCount=0，独立投影零结构错误警告。不调整他章跨章编号或旧结构冲突。

仅独立本地四工件，未提交推送，不改变教材、旧页、共享入口或保护范围。
