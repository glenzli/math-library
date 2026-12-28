# 《点集拓扑》度量空间的完美像第一可数

固定教材对象：推论154.4（54–56行）。
固定 Git `9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核
`math1227-audit-point-set-topology-second-pass-145-156-done`（结果树
`f47ebc6afd3283557042c4420dadd6a3e1cfe339`）及当前整页字节一致。
整页 SHA-256 `6a85a15ff7e90b866ab99eea34133f26a5e4b1ed06b31e772291a57b360988de`；
推论及证明54–56行 SHA-256 `e7b549a8f133066dd9fd3e1983ddd50f7ff64a5c3f7725886f18913dc8e8f6ab`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定源锚 h-b69cf3d049ac2328](../../../source-anchors/book-point-set-topology/15404-perfect-image-first-countable.md)。

真实固定前批依赖重新构建，字节一致：

- [PerfectImageBasis](../PerfectImageBasis.lean) `6fe784065fb7efac397c5425cfeae992c326acf2d9b5191236800cb68f47999c`
- [FiberOpenNeighborhoodBases](../FiberOpenNeighborhoodBases.lean) `464a09771303b3acf2c84b3e125c4ecd12e54e991e2ea3a0c6f4a8a12f5911fd`

154.3 [已核验标准复用](../CompactOuterBasisReuse/SOURCE_MAP.md) 不引入任何具名
项目引理；本处直接复用同一 Mathlib 标准紧集开膨胀结果。

## 实际数学语义

设 E 度量空间、B 具有任意原拓扑，f 连续、闭、满射、每条纤维紧致。
无须 f 开，无须目标空间已有任何度量或分离公理，无须源空间第二可数。

[实际 Lean 模块](../PerfectImageFirstCountable.lean)：

- `explicit_target_outerBasis`：对任意真实 b∈B，纤维 K=f⁻¹{b} 真紧且非空。
  已有 Mathlib `mem_thickening_iff_infDist_lt`、紧集正半径开膨胀包含于任意
  开外邻域、倒数列共末性、膨胀单调性，给正整数倒数半径的实际开外基；
  沿前批154.2实际 `saturatedCore_outerBasis` 得
  W({x | infDist x K < 1/(n+1)})，n∈ℕ，作为实际底点开邻域基。
  n+1 对应原 n≥1，无 n=0 分母。未重复构造154.3标准紧集证明。
- `explicit_target_hasBasis` 将上述真实开基识别为原拓扑下实际点邻域滤子
  `𝓝 b` 的 HasBasis。
- `firstCountable_of_perfect` 由真实的可数指标点邻域基，对每个实际点获得
  IsCountablyGenerated，得到真实 `FirstCountableTopology B`。
- `firstCountable_of_closed_compact_fibers` 使用 Mathlib 标准 IsProperMap
  与连续、闭、紧纤维的精确等价，直接核验原文所有假设。

原推论完整证明，同时提供原文直接构造的点邻域基作为可复用数学接口。
未找到 Mathlib 已命名的同一完美像第一可数定理；不重造已存在标准事实。
未计后续反例或练习。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1659 jobs 实际构建通过无源警告；4外部实际语义例全部编译：
原所有假设的FirstCountableTopology，原 W(U_n) 字面开/含点/共末，
实际点邻域滤子成员等价，以及真实 typeclass 到每点可数生成。
4公开（3锚定、1支持）实际标准三公理回放。
来源索引1完整新增对象4声明真实核验。
含实际15401、15402依赖与标准复用15403的书域投影15401–04
四页structure零错误警告，各issueCount=0；
MathWorkspace 3 matched/current/BuildPassed，11锚定（本批3新增），0unknown。
15403标准复用页无本地具名锚，未称本地BuildPassed。
本批仅独立四新本地路径，未改旧前批、共享入口或旧受限范围，不提交推送。
