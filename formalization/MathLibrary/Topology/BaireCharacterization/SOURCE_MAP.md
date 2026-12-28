# 《点集拓扑》Baire 空间的同胚刻画

固定教材对象为第162章定理162.3（第42–60行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `f1ee7bc112222fe480a266573c8e8907cbbc900a1bdc7ac20617db966df6dc1d`；
嵌套极限原理至完整判据36–60行 SHA-256
`fa0281a1b48ade176797e316828b671594c05ac79ee2843a75ba794fe0659ee2`；
原定理与证明42–60行 SHA-256
`e6eef07e1ee8b7730a17fa39de54a4f8991e178e970324d343a67d84c7f22c66`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-f404626cefabdb75](../../../source-anchors/book-point-set-topology/16203-baire-characterization.md)。

## 完整数学语义

[Lean模块](../BaireCharacterization.lean) 实际复用已严格验收的
[162.1 Baire 空间真实拓扑结构](../BaireSpaceStructure.lean)
SHA-256 `27562597d0465270c47358a2504e64f59862ac0574a4a611b376207daa46c937`，
[162.2 真正可数无限开闭划分](../CountablyInfiniteClopenPartition.lean)
SHA-256 `aa8fc2b88dbec850cd01777bcbe18e0cf47ebfbf3da08c7c3e973c46185f2b03`。
两实际模块及原稳定页按字节匹配，并一并隔离编译。

原非空拓扑 X，主定理 `baire_characterization` 精确断言
`Nonempty (X ≃ₜ (ℕ → ℕ))` 当且仅当实际 `PolishSpace X`、
开闭集合构成真实拓扑基、任意点的任意实际邻域均不紧。
右向不是仅给某种双射或连续映射。

* 必要性由162.1的真实相容完全度量与可分性建立标准 PolishSpace；
  真同胚的闭嵌入性质转移 Polish，拉回标准空间的开闭基并放大为全部开闭集合的基；
  真同胚保持邻域，连续像保持紧，故无紧邻域条件也被转移。
* 充分性首先通过标准 `upgradeIsCompletelyMetrizable` 在**原拓扑**上选择
  真实相容完全度量，并保留可分性。以根的真实全空间非空开闭集为起点，
  在每个有限反向前缀 List ℕ 对应真实非空开闭节点上调用162.2，
  用真实双无限分支划分（每个自然数一个非空开闭子集）形成递归树。
  所有子集对各父节点两两不交、并恰为父节点，且直径严格小于
  相应层的 2 的负次幂。
* 用该实际树构造 `CantorScheme` 并真实证明 closure-antitone、disjoint、
  vanishing diameter、每节点非空。复用 Mathlib 既有
  `ClosureAntitone.map_of_vanishingDiam`、`Disjoint.map_injective` 与
  `VanishingDiam.map_continuous`，得真正全定义、单射、连续的分支极限映射。
* 独立构造每个真实点的逐层兼容地址，按节点覆盖选包含该点的孩子，
  归纳证地址前缀与递归节点一致。所有层含该点，缩径保证该点就是映射极限，
  所以真实满射。再次归纳用同层分支互斥证明含同一点的同层节点前缀相同，
  从而明确证明每个真实柱集的像**等于**对应开闭节点。
* 标准柱集族是实际拓扑基；上述精确像等式给正向实际 IsOpenMap。
  真实 `Equiv.ofBijective` 与 `toHomeomorphOfContinuousOpen`
  构造 `homeomorphOfMetric`，其型为真正 `(ℕ → ℕ) ≃ₜ X`，
  具有连续逆。特别不在非紧源上误用紧到 Hausdorff 连续双射判据。

Mathlib 已有一般 CantorScheme 的分支限值、单射和连续性，直接复用；
无限开闭划分及地址、柱集像和正向开放的专项证明是实际数学增量。
未发现原完整 Baire 空间同胚刻画的直接标准声明。
1完整编号对象、2公开锚声明（实际同胚定义及完整充要判据）、30私有辅助。
至此162章三个编号对象均严格具有完整证明；不额外计未编号例子。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离实际1687 jobs构建通过，无源警告；四外部真实 Lean 验证例核验
存在实际双向连续双射、必要性质、正向开且反向连续、标准Baire空间特例。
verify_sources.py 核验精确源、稳定锚及两公开声明真实传递公理，仅标准三公理；
30私有同源实际公理回放，29标准三公理、节点类型缩写1无公理依赖。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 全通过，
3匹配/current/build-passed、4锚声明（含2实际依赖）、0未知/漂移；
实际书域16201–16203联合结构零错误与警告，各页issueCount=0。
仅新增独立四本地工件，不提交推送、不改旧依赖、共享入口、受限范围或结构冲突。
