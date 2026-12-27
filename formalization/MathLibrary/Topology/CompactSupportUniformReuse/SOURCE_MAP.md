# 《点集拓扑》紧支连续函数的一致连续性：Mathlib 直接复用

固定教材对象：第178章命题178.2（第39–41行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 与严格第二轮独审 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）和当前稿的本对象37–43行逐字一致：
SHA-256 `e9935f8b51f93d116f58d4ffda708271efbc46602a5ad1254336aeaa6305ed48`；
命题39–41行 SHA-256 `74c5b6ff03b27d38bb8cdb2f70e30be9065e43def2a84e01525668ec6a7150a5`。
固定整文件 SHA-256 `34c2807fc75ad6f82c5b40d50cad2d07a1edc91f26f810a20b3ee1a7a4c78329`，
独审及当前整文件 SHA-256 `62198d79ca93927881e7f31a31ed3da079f11f950acee864148d1d46ea9075a0`；
整文件差异发生在后续178.3，本次不触后续未固定内容。

[匿名 Lean 语义复核模块](../CompactSupportUniformReuse.lean) 对应
[稳定锚 h-e7e5263abb1e376a](../../../source-anchors/book-point-set-topology/17802-compact-support-uniform-reuse.md)。
实际独立书域页 book-point-set-topology/17802。

## 标准直接复用

原文两个结论直接使用已有 Mathlib 声明，且标准结果不需要真度量空间假设：
实际 Continuous.bounded_above_of_compact_support 给连续紧支映射全局范数界，
Real.norm_eq_abs 转换为绝对值；HasCompactSupport.uniformContinuous_of_continuous
给实际一致连续，Metric.uniformContinuous_iff 与 Real.dist_eq 精确展开为对任意两点
全局的 epsilon–delta 条件。匿名 Lean 例（3个）检查：
1. 原文真实有界与一致连续合取；
2. 原文实际全局 epsilon–delta 量词及绝对值估计；
3. 无需真度量假设的更强标准结论。

索引 status=mathlib，1个标准复用编号对象，零新增命名定义或定理。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 1422 jobs 通过，全部三匿名例编译。
五个实际标准 Mathlib 声明的公理均真实打印并由 verify_sources.py 回放，
全部仅依赖标准 propext、Classical.choice、Quot.sound。
固定源整文件/片段哈希、正式锚及稳定路径经 source verifier 验证。

独立 Math Workspace prepare、lean verify/capture/build/coverage/dependencies 均完成。
实际正式页 bookKey=book-point-set-topology、chapter=17802、issueCount=0；
独立 prepare 与相邻17801页联合扫描均零错误警告。
本例不新增命名同义定理，因此0本地具名Lean锚，coverage如实列该命题无本地具名锚；
按已验证Mathlib源索引计标准复用，不冒充本地BuildPassed项目证明。
本次不涉及后续178.3/178.4、不修改旧批、共享入口、教材或配置。
