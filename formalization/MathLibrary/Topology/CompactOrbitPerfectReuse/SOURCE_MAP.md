# 《点集拓扑》紧群作用的开完美轨道商：Mathlib 直接复用

固定教材对象：第171章定理171.2（第30–38行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格第二轮独立审核成果
`math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）和当前稿源整文件逐字一致。
整文件 SHA-256 `14bb64c5d3ab31e7b350b3f8d014a523e27bc8221603b6a9eab43fd0c3e1a9cb`，
作用、饱和与定理第7–38行 SHA-256 `5541dd064856ed9e0f00abb0e6847a094be33c4d15cfab5fb91dcec9d55f7cf4`，
完整定理30–38行 SHA-256 `8f3947632777fe45ba3d6988b9e3ead2f9439ac6b2ceb302cdc392bd64ae3a75`。
[精确来源索引](SOURCE_INDEX.jsonl)；[稳定锚 h-0a455783a21d787e](../../../source-anchors/book-point-set-topology/17102-compact-orbit-perfect-reuse.md)。

## 标准直接复用

[匿名 Lean 语义复核](../CompactOrbitPerfectReuse.lean) 采用真实 Mathlib
`Quotient (MulAction.orbitRel G X)`，具有实际商拓扑。连续作用与紧拓扑群
假设完整，不附加 Hausdorff 或度量条件。没有增设命名同义定理。

四个匿名内核例验证原文：

1. 饱和精确等式，直接用 `MulAction.quotient_preimage_image_eq_union_mul`。
2. 各个代表元的实际纤维恰等于连续轨道映射的值域，使用真正的商相等与轨道关系。
3. 原定理完整的连续、开、闭、满射、所有纤维紧五性质合取。连续性、开放性和闭映射性直接
   用 `continuous_quot_mk`、`isOpenMap_quotient_mk'_mul`、
   `MulAction.isClosedMap_quotient`，满射由实际商构造，任意纤维紧致由轨道的
   值域性质、`isCompact_range` 与 `Continuous.smul`。
4. 对任意闭集的商像闭，直接复用上述闭映射定理。

索引 status=mathlib，1完整教材编号对象标准复用、0新增命名声明；不冒充新项目证明。

## 核验

Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`），
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
实际隔离 lake build 1246 jobs，四匿名例全部编译；verify_sources.py
固定源与稳定源锚哈希核验，8已有标准声明实际公理重放（7仅标准三公理、1无公理）。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 正常，独立正式页
bookKey=book-point-set-topology、chapter=17102、issueCount=0，prepare 零错误警告。
当前171章本次只新建17102页，未宣称其它编号已覆盖；和其他章节合并扫描可能呈书域编号间距告警。
无本地命名Lean锚，coverage真实列其为 eligible Markdown 对象无本地具名Lean锚，
按来源索引直接复用统计，不作本地锚 BuildPassed 计数。
未修改教材、前批、共享配置、聚合路径或受限范围。
