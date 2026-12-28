# 《点集拓扑》紧开函数空间的第二可数性：Mathlib直接复用

固定教材对象为第167章定理167.2（第23–39行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `ba258d5531dfd8418c1ac3d6edccc160d9fb306ccf422706ae52e5edc711b5d7`；
设定至原定理17–39行
`ba3fdbe1b3d86b9db05df24747abe1760345c1cfb2e424cf03d34f662c81281d`；
原定理与证明23–39行
`38be70b94cb2dab24258d4889e26e96151711bab9ff7712b5a3493120ef4a965`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-93fc86519b7b3c71](../../../source-anchors/book-point-set-topology/16702-compact-open-second-countable-reuse.md)。

## 标准直接复用

[匿名 Lean 模块](../CompactOpenSecondCountableReuse.lean) 使用 Mathlib 实际的
`ContinuousMap` 紧开拓扑，原文假设为 X 局部紧 Hausdorff 且第二可数，
Y 第二可数。标准 `ContinuousMap.instSecondCountableTopology` 实际完整覆盖结论，
且其成立甚至不需源空间 Hausdorff。

五个真实匿名语义例分别验证实际紧开拓扑第二可数、实际可数拓扑基存在、
任意开邻域具有基成员细化、函数空间可分以及任意给定紧开子基邻域的
实际可数基细化。Mathlib 原证明以可数基成员的紧穷竭构造紧集并生成拓扑，
与教材使用紧闭包族有限交的证明路径不同；这里精确覆盖原编号定理结论，
不声称额外形式化了原文特定闭包基构造或另一个编号引理167.1。
索引 status=mathlib，1完整编号对象直接复用，0新增命名证明。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离实际902 jobs构建及五个匿名语义验收例通过；verify_sources.py 已核验精确
源码、源锚及7已有标准声明的传递公理（6项标准三公理、1项标准二公理）。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 正常。
独立正式页实际 bookKey=book-point-set-topology、chapter=16702、issueCount=0，
零错误及警告。与已释放16801、16802的联合正式页投影有一个跨章节编号
chapter-gap 警告，落在16801；新页16702仍issueCount=0，无错误。
无本地具名 Lean 锚，按来源索引计直接复用，不计本地命名BuildPassed。
不改旧页或共享结构冲突。

仅独立本地四工件，未修改教材、共享入口、保护范围或已释放结果，
未提交推送。
