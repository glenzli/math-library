# 《点集拓扑》完美映射保持基数与第二可数性

固定对象：定理154.1（14–24行）。
固定 Git `9619e946769a296c10806867a75ce91b94ef6b4c`、独立严格第二轮审核
`math1227-audit-point-set-topology-second-pass-145-156-done`（结果树
`f47ebc6afd3283557042c4420dadd6a3e1cfe339`）及当前整页字节一致。
整页 SHA-256 `6a85a15ff7e90b866ab99eea34133f26a5e4b1ed06b31e772291a57b360988de`；
原饱和邻域定义与性质7–12行 SHA-256 `5e2e2f2f38fa89f6a800d626ed1e460f6c14476863ca458a25f4f012a45f5767`；
原定理14–24行 SHA-256 `8fa5a979ef9554d71e3bc87ee64182cb477be313dbfca2c7c452a4ebc55b08ec`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定源锚 h-22281067c4d0a3f9](../../../source-anchors/book-point-set-topology/15401-perfect-image-basis.md)。

## 完整数学语义

原假设：f:E→B 连续、闭、满射且每条纤维紧；源和目标为任意拓扑空间，
无需 Hausdorff、可度量或开映射。
[实际模块](../PerfectImageBasis.lean) 定义严格的源构造：

- `saturatedCore f U` = (f '' Uᶜ)ᶜ，
  实际成员 iff 该点整条纤维被 U 包含；
  U 开时由闭映射得到开集，完整原像确实包含于 U。
- 对源基 A，`finiteUnion T` 为有限个实际基成员 T:Finset A 的并。
  `imageBasis f A` 是所有这种 W(U) 的实际值域。
  `isTopologicalBasis_imageBasis`：所有这些成员开；任一底点 b∈O，
  其实际紧纤维覆盖于 f⁻¹O 内。以实际位于 f⁻¹O 内的源基成员覆盖，
  紧性取得实际有限子覆盖，用 Finset.map 将子族的成员嵌回 A。
  其并 U 夹在整条纤维和 f⁻¹O 之间。满射保证 W(U)⊆O，
  且 b∈W(U)，所以全族确为实际开基。
- `imageBasis_cardinal`：Finset A 是 List A 的满射像，已有 Mathlib
  证明 List A 的基数≤max aleph0 (#A)。再由实际 range 基数不增长，
  任无限 κ 且 #A≤κ，就得到同一实际目标基基数≤κ。
  显式 Cardinal.lift 对比任意不同宇宙 u/v 的源、目标；有限源基
  也在此上界范围之内。
- `exists_basis_cardinal` 在原文四条件下给真正的目标开基存在及精确无限基数上界。
- `secondCountable_of_perfect` 从 Mathlib 实际可数源基出发，
  Finset A 可数，以上真实目标基可数，故得到 SecondCountableTopology B。

直接复用 Mathlib 的 proper map/有限子覆盖/基判据/基数理论，
未找到本完整闭紧纤维映射基数保持结论的已有直接定理。
未计154.2/.3/.4、反例或习题；不依赖其他项目自定义模块。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1043 jobs 实际构建通过无源警告。5外部真语义例实际编译：
任独立宇宙无限基上界的原条件结论、具体有限并邻域见证、字面 W(U) 等式及开/原像性质、
第二可数源到目标、κ=aleph0 的实际可数原基值域。10公开声明（4锚定6支持），
1私有辅助；11实际公理回放8标准三、2仅propext/Quot.sound、1无公理。
来源索引1新增对象10声明核验，正式书域唯一页15401结构零错误警告、
issueCount0；MathWorkspace 1 matched/current/BuildPassed、4锚定，0unknown。
仅纯抽象数学，新增独立四本地路径，不修改旧批、共享入口与旧受限范围。
未提交或推送。
