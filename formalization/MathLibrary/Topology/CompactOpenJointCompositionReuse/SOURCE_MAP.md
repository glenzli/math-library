# 《点集拓扑》紧开拓扑联合复合：Mathlib 直接复用

固定教材对象为第168章定理168.2（第38–62行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `f7a183fa690452025dd77da4dd1e01cef60e65f1bc066dd03181564e0dfccbe2`，
完整原定理与证明38–62行 SHA-256
`599c7876e43f202f1d31cb6db3911c721308fcf8e11d5ab07cf046d3aa62b5b4`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-c859cbe5a49c5ed7](../../../source-anchors/book-point-set-topology/16802-compact-open-joint-composition-reuse.md)。

## 标准直接复用

[匿名 Lean 模块](../CompactOpenJointCompositionReuse.lean) 复用
`ContinuousMap.continuous_comp'` 及 `continuous_swap`，精确得到原文外函数优先的
乘积顺序，不需要另造同义证明。中间空间 Y 局部紧 Hausdorff；X 和 Z
只给拓扑，不加紧性、分离、度量或非空条件。Mathlib 的既有定理事实上更一般，
只需中间及目标空间满足 `LocallyCompactPair`。

五个实际匿名例验证：原文乘积次序与库乘积次序的连续性；
任意公共参数连续变动的复合；任意实际紧开子基原像开；以及原文证明的
紧邻域矩形构造——对包含 g(K) 的合适开集 V 和紧集 L，V⊆L 且 f(L)⊆U，
对应的函数邻域矩形完整落在复合映射的子基原像内。最后一例由已有
`exists_mem_nhdsSet_isCompact_mapsTo` 给出紧邻域，并用其内部为 V，
不忽略空紧集情形。所有例使用真正的紧开拓扑和实际复合。

索引 status=mathlib，1完整编号对象直接复用、0新增命名声明。
至此第168章三个编号对象全部单独覆盖：168.1、168.2直接Mathlib，
168.3此前已有完整有理数线反例项目证明。本次不把未编号指数律另算对象。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。隔离实际901 jobs构建及
五个匿名语义验证例通过；verify_sources.py 核验精确源码、源锚及七标准声明的
实际传递公理（4项标准三公理、2项标准二公理、1项无公理）。无新增公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 正常。
正式页 bookKey=book-point-set-topology、chapter=16802、issueCount=0；
16801与16802联合正式页扫描也零错误警告。无本地命名锚声明，按精确来源索引计复用，
不计本地具名BuildPassed，不改旧结构冲突或前批。

仅独立本地工件，未修改原教材、共享入口或保护范围，未提交推送。
