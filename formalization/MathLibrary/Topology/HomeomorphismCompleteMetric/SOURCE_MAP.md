# 《点集拓扑》同胚群的相容双向完备度量

固定教材对象：第169章定理169.3（第74–88行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格第二轮独立审核成果
`math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）与当前稿整文件逐字一致。
整文件 SHA-256 `0f30fbf982e13c81b54bd93e08f313dfe8dad5c37c0f74530d033ae19d1d53c2`，
实际双向距离定义至定理66–88行 SHA-256 `fe19c6ca17519e2bc919e43499bd281687e273ffb2a568fd76daf51b11867b18`，
完整定理74–88行 SHA-256 `b07e45df659fa2d9e94c62b0597c956b1fd1b7a5e5f80cb5189f9fdae2a68c69`。
[精确来源索引](SOURCE_INDEX.jsonl)；[稳定锚 h-d45ede5c2259fe9d](../../../source-anchors/book-point-set-topology/16903-homeomorphism-complete-metric.md)。

## 完整数学语义

[Lean模块](../HomeomorphismCompleteMetric.lean) 使用前两个已严验源的真正连续模及原一致度量/群结构：
[169.1](../ContinuousCompositionModulus.lean) SHA-256
`6b522e8b75208e91b36c5ed33322dd6d47ce5769a2da05a45bcc777646db3199`；
[169.2](../HomeomorphismUniformGroup.lean) SHA-256
`aefdefaddff656a6cd8c63a3afd326244d1413480af6fc86a0cf195fd28fa199`。
依赖文件和源锚与实际旧路径逐字一致，未修改。

* `pairMap` 是从同胚到真实 L1 积的正、逆连续映射对，`pairMap_injective`
  保证真单射。`bidirectionalMetric` 由此诱导 MetricSpace（局部选取结构，不新增
  全局实例），`bidirectional_dist_eq` 精确证明原文正逆一致距离之和，不以 max 或
  其他相容距离代替。`pairMap_isometry` 为真实等距性。
* `inversePairs` 是两方向复合均恒等的真正逆对集合，`range_pairMap` 双向证明
  实际值域正好是它，逆方向构造真实Homeomorph。闭性 `isClosed_inversePairs`
  直接复用Mathlib连续复合与Hausdorff空间闭相等集合。
* `bidirectional_complete`：实际 L1 连续函数积完备、值域闭且等距，得到真正
  CompleteSpace。`bidirectional_secondCountable` 使用标准紧域连续映射空间
  第二可数、积第二可数及嵌入；`bidirectional_separable` 给真实可分性。
* `old_pair_continuous` 复用169.2真实原一致距下逆连续性。由它与前向投影的
  实际连续性，`bidirectional_topology_eq` 证明两个度量的 TopologicalSpace
  结构完全相等。`original_polish_group` 在明确选取原MetricSpace和原Group
  结构时给真实 PolishSpace 与 IsTopologicalGroup。

完整1编号对象，5锚结论及9公开支持（含3定义），合计14实际项目声明。
原单向一致距离不被宣称完全；源的双向度量精确实现。标准函数空间完全/第二可数、
普通积L1度量、普通闭子集完备与连续复合直接复用，不重复。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。实际隔离2074 jobs完整
构建（含两真实依赖）；7外部例确认精确加和距离、完备、可分、任CauchySeq实际极限存在、
拓扑等式、原Polish拓扑群及闭值域。verify_sources.py 核固定源、锚、14项目声明实际
公理重放均仅标准三公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 通过；
联合16901–16903三实际页3 matched/current/build-passed、9锚声明，0 unknown、零错误警告。
新正式页 bookKey=book-point-set-topology、chapter=16903、issueCount=0。
依赖比较3 unavailable（书域页无额外依赖标注）不是内核失败。
仅保留本地验收成果，未修改教材、旧批、共享路径或受限范围，不提交推送。
