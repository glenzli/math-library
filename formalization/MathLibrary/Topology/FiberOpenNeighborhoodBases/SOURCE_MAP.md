# 《点集拓扑》闭满射底点和整纤维的开外邻域基

固定教材对象：定理154.2（32–41行）。
固定 Git `9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核
`math1227-audit-point-set-topology-second-pass-145-156-done`（结果树
`f47ebc6afd3283557042c4420dadd6a3e1cfe339`）及当前整页字节一致。
整页 SHA-256 `6a85a15ff7e90b866ab99eea34133f26a5e4b1ed06b31e772291a57b360988de`；
原外邻域基定义30行 SHA-256 `8736bf42164382a06e0c3baac5ea9a9ef8d6760d65d686c5cb71b84603ce9913`；
定理32–41行 SHA-256 `fc8ce6e84aee85a46ed44afb6707b671c43816bc18307936681404f00054b558`；
直接任意基数备注43行 SHA-256 `a5bd4ced711f278062b0dd25380443ff6349881ddbf7b796fa097588e049febc`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定源锚 h-3250dbc118c99ee2](../../../source-anchors/book-point-set-topology/15402-fiber-open-neighborhood-bases.md)。
实际前批154.1 [模块](../PerfectImageBasis.lean) SHA-256
`6fe784065fb7efac397c5425cfeae992c326acf2d9b5191236800cb68f47999c`，字节一致并重新实际构建。
本批仅复用其中 W(U) 定义与不要求紧纤维的成员/开/原像性质。

## 完整真实数学语义

设 f:E→B 连续闭满射，b∈B，K=f⁻¹{b}。不要求 K 紧，
也不要求 E、B Hausdorff、可度量或 f 开。
[实际模块](../FiberOpenNeighborhoodBases.lean) 中：

- `IsOpenOuterBasis K U` 定义原意：每个 U_i 开且包含整 K，
  任何包含 K 的开集 O 都包含某一 U_i。此非各点邻域基的简单并集。
  `IsOpenOuterBasis.hasBasis` 对应标准整个集合真实邻域滤子 `𝓝ˢ K`。
- `countablyGenerated_nhdsSet_iff` 证明该滤子的标准 IsCountablyGenerated
  与实际自然数指标开外邻域基存在等价，正向复用 Mathlib
  `hasBasis_nhdsSet` 及其开 antitone subbasis，反向取真实滤子基。
- `preimage_outerBasis` 给原文具体正向：从任意指标族 V_i 的底点开邻域基，
  取原像 f⁻¹(V_i)。若 O 含整纤维且开，W(O) 含 b 且开，
  选 V_i⊆W(O)，真实完整原像 f⁻¹(V_i)⊆O。
- `saturatedCore_outerBasis` 给具体反向：从含整条纤维的开外邻域基 U_i，
  取 W(U_i)=(f(E∖U_i))ᶜ。每个含 b 且开。任底开 O 含 b，
  原像含整纤维，从而有 U_i⊆f⁻¹O；对任 W(U_i) 内底点，
  满射取真实纤维点证 W(U_i)⊆O。
- `exists_outerBasis_iff` 双向保留任意 `Sort*` 指标，
  因此任何同一个指标类型的基存在等价，包含原43行任意基数备注的实质。
  未另定义最小基数函数，备注不另计算对象。
- `countable_point_iff_fiber_outerBasis` 精确得到原编号定理：
  (𝓝 b).IsCountablyGenerated iff ∃ U:ℕ→Set E, IsOpenOuterBasis K U。
  `countable_point_iff_fiber_filter` 对应标准滤子表达式，直接复用
  `IsClosedMap.comap_nhds_eq` 与 `Filter.map_comap_of_surjective`
  及标准 countably-generated map/comap，不重复已有 Mathlib 定理。

未计154.3/.4、后续反例或习题。无非本批授权的教材依赖。

## 验收

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1044 jobs 实际编译通过无警告；5外部语义例实际编译：
字面开外邻域基原定理无紧性条件、具体原像基转换、具体 W(U) 基转换、
任一同指标的基存在等价、标准真实邻域滤子可数生成等价。
8公开声明（4锚定4支持），实际标准三公理回放7声明、1定义无公理。
来源索引1新增对象8声明实际回放。
实际含固定前批15401的新二页书域投影零错误警告，2 matched/current/BuildPassed，
8锚定（本批4新增），0unknown，两页issueCount均0。
仅独立新四本地工件，未修改已释放文件、共享入口或旧保护范围，
无提交推送。
