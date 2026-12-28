# 《点集拓扑》Polish 空间的 Baire 开满射参数化

固定教材对象为第164章定理164.2（第44–61行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整页字节一致。
整文件 SHA-256 `ba44ad3e021f576a9eceaaca754603c878af99a9b5fdf342a89e04062ced3abc`；
前置开覆盖与开覆盖树7–40行 SHA-256
`30099f0fe4249be42dcab787b44be6bf45f4f2194f86f08e5750af67981e3765`；
原定理、完整证明及商映射44–61行 SHA-256
`b2c3f5d8fc28874d456bc91c344a32a353396a775f7f64b214b5fec6d9f4bf06`；
连续上下文7–61行 SHA-256
`744053ff17c6a32c370e38c99788be2c314213e04f776e432e5d5896b67b4765`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-550bcee9b8a34dc0](../../../source-anchors/book-point-set-topology/16402-open-baire-parametrization.md)。

## 完整数学语义

[Lean模块](../OpenBaireParametrization.lean) 实际复用已严格验收
[163.1 普通前缀树与闭分支空间](../ClosedPrefixTrees.lean)
SHA-256 `069538216c3ce02d70053320db0e2be8b7317734b4cf6363cc2d4e4969d24764`，
[163.2 修剪树的真实分支延伸](../PrunedTreeCompactness.lean)
SHA-256 `13f667d2067c8f54eb7c2c20652198f320c9f3379fdb4074f9e90e732ecce749`；
实际源码与两原锚逐字匹配。

* `exists_buffered_open_cover` 完整证明前置 (164.1)：对非空开 U 选具有闭包余量的
  非空足够小的实际开球；闭包包含于 U，闭包有界且直径严格小于 ε。
  复用 Lindelöf 可数子覆盖得到真正的自然数枚举（可以重复成员，故有限覆盖也允许）。
* `openScheme` 使用标准库反向列表 scheme 后明确反转为原文正常顺序有限词。
  证明根为全空间、每节点实际非空开、所有自然数孩子全定义，
  各孩子并恰为父节点、孩子闭包包含于父开节点、闭包直径严格小于对应 (2^{-n})。
  完整验证 (164.2) 中真正开覆盖与闭包余量，而不是仅假定存在一个连续像。
* 标准 `CantorScheme.ClosureAntitone.map_of_vanishingDiam` 与
  `VanishingDiam.map_continuous` 直接复用，构造真正全定义连续分支极限。
  `parametrization_mem` 实际属于各原开节点；
  `closure_inter_eq_singleton` 证明实际闭包全交等于该极限单点，
  用下一层闭包包含于当前开节点给反向唯一性。
* `parametrization_dist_lt_of_word_eq` 明确证明正长度 (n>0) 共同前缀的像点严格距离界
  (2^{-n})。原文46–49行连续性估计在根 (n=0) 不需要、且对无界空间通常不成立；
  本证明保留实际从第一个正层开始的准确范围，未改原教材文本。
* 为得到精确柱集像，对任意目标点 y 定义**真实**前缀树：节点为所有包含 y 的开节点。
  闭包余量与覆盖父集使其真正非空、前缀封闭、每个节点有孩子。
  复用163.2从指定节点延长至合法无限分支；y 属于各分支开节点，
  由缩径唯一性得到分支极限正是 y。
  `parametrization_image_wordCylinder` 证明对任意普通有限词 s，
  `parametrization '' wordCylinder s = openScheme s`，完整实现 (164.3)。
* 空串柱集给真实满射，标准 Baire 柱集基和上述精确像等式给实际开映射，
  已有连续开满射的 Mathlib 商映射结论直接复用。
  `exists_open_baire_parametrization` 在任意非空 Polish 空间的**原拓扑**
  （选择实际相容完全可分度量）证明存在真实连续、开、满射且商的函数。
  不断言单射、紧纤维或完美映射。

Mathlib 已有从 Baire 到一般非空 Polish 空间的连续满射，但没有本对象中
额外的实际开性及精确柱集像；其已有弱结论不重复实现。
1完整编号定理164.2；前置 (164.1) 覆盖和 (164.2) 开树构造均实际证明作为支持，
不另计编号公式、未编号例子。18公开手写声明（4主锚、14支持），17私有辅助。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1687 jobs 实际带依赖构建成功，无源警告。
7个外部真实 Lean 例包括闭包余量小覆盖、父子全覆盖、闭包全交单点、
任意词柱集精确像、正层距离界、连续开满射商映射的联合属性及通常实数线例。
18公开实际公理回放均仅标准三公理；17私有支持1无公理，16标准三公理。
Math Workspace依赖联合结构跨章间距导致1个 chapter-gap 警告，独立本书域新页
结构零错误警告，issueCount=0；实际两依赖与本对象联合锚、内核及源验证通过。
仅新增独立四本地工件，不提交推送，不改旧批、共享入口、受限范围或旧结构冲突。
