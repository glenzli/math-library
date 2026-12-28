# 《点集拓扑》固定前复合与后复合：Mathlib 直接复用

固定教材对象为第168章命题168.1（第9–32行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `f7a183fa690452025dd77da4dd1e01cef60e65f1bc066dd03181564e0dfccbe2`，
设定至完整原命题第7–32行 SHA-256 `c0c617bc82fa693eafdcf2d9cacb888d8d26162150e6d1c816662fef6abb991f`，
命题与原证明第9–32行 SHA-256 `91b9463f9e943b2144094b84ba21f241306f1568ec6feb728389d1b0199573e4`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-d321781550870fd9](../../../source-anchors/book-point-set-topology/16801-compact-open-fixed-composition-reuse.md)。

## 标准直接复用

[匿名 Lean 模块](../CompactOpenFixedCompositionReuse.lean) 对任意三个拓扑空间，
直接使用真实带紧开拓扑的 `ContinuousMap`。六个匿名例实际验证：

1. 固定内函数，前复合连续，直接使用 `ContinuousMap.continuous_precomp`。
2. 固定外函数，后复合连续，直接使用 `ContinuousMap.continuous_postcomp`。
3. 前复合的紧开子基原像恰为以原紧集的像为参数的映射集。
4. 后复合的紧开子基原像恰为以原开集的逆像为参数的映射集。
5. 前复合的上述每个子基原像确实开。
6. 后复合的上述每个子基原像确实开。

原文不要求局部紧性、Hausdorff、度量或非空；示例也无额外条件。
Mathlib 已有精确结论，索引 status=mathlib，1个完整编号对象直接复用，
0新增命名证明，不重造同义定理。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。隔离实际901 jobs构建及
六匿名语义验证例编译通过；verify_sources.py 核验精确源码、源锚及四标准声明，
三公理或其子集，`Set.mapsTo_image_iff` 无公理依赖。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 正常；
独立正式页 bookKey=book-point-set-topology、chapter=16801、issueCount=0，
零结构错误警告。无本地命名Lean锚，coverage如实列相应教材对象无本地命名锚，
计直接复用而非本地具名BuildPassed。不修改任何旧锚或结构冲突记录。

只新增独立本地工件，不改变教材、共享入口、保护范围或已释放批次，
未提交推送。
