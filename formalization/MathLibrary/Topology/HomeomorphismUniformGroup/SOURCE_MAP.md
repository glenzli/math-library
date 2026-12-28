# 《点集拓扑》紧度量空间同胚群的逆映射

固定教材对象：第169章定理169.2（第43–60行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格第二轮独立审核成果
`math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿整文件逐字一致。
整文件 SHA-256 `0f30fbf982e13c81b54bd93e08f313dfe8dad5c37c0f74530d033ae19d1d53c2`，
一致距与连续模至本定理第7–60行 SHA-256 `b403a3b8f542cb129971dc6a9c7c92474232ce93654141489fc6e9228e763caa`，
完整定理43–60行 SHA-256 `5a0701c168d0723e03bc0589fccf4a4a2df173cb3561d17d81cc494e77c2bc20`。
[精确来源索引](SOURCE_INDEX.jsonl)；[稳定锚 h-a15ae01a59ce4459](../../../source-anchors/book-point-set-topology/16902-homeomorphism-uniform-group.md)。

## 数学语义

[Lean模块](../HomeomorphismUniformGroup.lean) 源对象全部语义通过。

* `homeoMap`、`uniformMetric`：真实同胚进入Mathlib紧域连续映射空间，沿实际单射
  诱导原一致度量；`homeoMap_injective` 与 `homeoMap_isometry` 验证此意义。
  `homeoGroup` 是真正Group结构，乘法是函数复合、恒等和逆按通常同胚定义。
  局部实例明确选用这两个结构，不将它们设为全局实例。
* `dist_inverse_le`：固定同胚 h，对任一点 y，代入 h'⁻¹(y)，应用固定 h⁻¹ 的
  真正连续模控制点值差，再用一致距控制全体点。直接复用
  [169.1 已验的实际连续模](../ContinuousCompositionModulus.lean)，该依赖文件 SHA-256
  `6b522e8b75208e91b36c5ed33322dd6d47ce5769a2da05a45bcc777646db3199`，
  原四路径未改。此不等式不是预置模的假设。
* `continuous_inverse`：使用真实连续模正侧趋零与零值，处理距离为零或正两种情况，
  证明原一致度量真正Continuous 的逆映射。
* `continuous_compose`：沿真实等距嵌入，直接复用已有
  `ContinuousMap.continuous_comp'`，不重复标准连续映射复合定理。
* `uniform_topological_group`：真实 `IsTopologicalGroup` 性质，其中乘法和逆
  恰为前述结构，不仅是两个任意函数连续。

1完整编号对象、3锚声明、6公开支持（其中实际3定义）共9实际项目声明。
5外部实际例验证原一致距、群乘法公式、逆估计、逆连续和完整拓扑群属性。
原文169.3的双向完备度量是另一个对象，此处未申请其覆盖。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。实际隔离1881 jobs构建成功，
含真实169.1依赖；5外部实义例编译成功，verify_sources.py 真实源码和稳定锚哈希核验，
9声明实际公理重放均仅标准三公理。实际 Math Workspace prepare/lean verify/capture/build/
coverage/dependencies 通过；联合两页2 matched/current/build-passed、4锚声明，0 unknown，
新页 bookKey=book-point-set-topology、chapter=16902、issueCount=0，16901–16902联合
零错误警告。依赖比较2 unavailable（无另外Markdown依赖标注），并非内核构建失败。
只保留本地成果，不修改教材、前批、共享配置或受限范围，不提交或推送。
