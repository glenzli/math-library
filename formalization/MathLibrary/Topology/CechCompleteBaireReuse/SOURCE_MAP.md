# 《点集拓扑》Čech 完备空间的 Baire 性：Mathlib 直接复用

固定教材对象：第186章定理186.1（第9–22行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git、严格第二轮独审 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）与当前稿整文件逐字一致。
整文件 SHA-256 `b29e010fec800208aa6cddceff8dc48897cef054a93d9b3b865e0af5b229143e`；
原定义及定理7–22行 SHA-256 `52f1374041a07f989e4040be2b48e073f0c60e20db4152ab487f113da782faa8`；
定理9–22行 SHA-256 `e5f8effc679e164d67ef38fbf384d270d34be992e55073e0f7e54d8bb897ab61`。

[匿名 Lean 语义复核模块](../CechCompleteBaireReuse.lean) 对应
[稳定锚 h-3e8a879716b37819](../../../source-anchors/book-point-set-topology/18601-cech-complete-baire-reuse.md)。
实际独立书域页 book-point-set-topology/18601。

## 标准直接复用

原文是实际 Gδ 紧化空间的 Baire 性，Mathlib 已有更一般的
IsGδ.of_t2Space_locallyCompactSpace，适用于局部紧 R₁ 空间任真实 Gδ 子空间。
紧 Hausdorff 空间由现成实例满足其条件。真实稠密嵌入通过
IsDenseEmbedding.isEmbedding、Topology.IsEmbedding.toHomeomorph 得到原空间
到实际像的同胚，Homeomorph.symm 与 Homeomorph.baireSpace 将真实 Baire
性质搬回原空间。BaireSpace.baire_property 给实际任可数稠密开集交的稠密性。
匿名 Lean 例（3个）分别验证：
1. 给定实际紧 Hausdorff 紧化及实际 Gδ 稠密像；
2. 原定义关于某个实际紧 Hausdorff Gδ 紧化存在的全量词形式；
3. 实际任可数稠密开集交的稠密性。
不需非空假设亦成立。索引 status=mathlib，1个标准复用对象、零新增命名定义或定理。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 922 jobs 通过，三个匿名例真实编译。
六个实际标准声明的公理均真实打印且由 verify_sources.py 回放，
4个仅依赖标准 propext、Classical.choice、Quot.sound，2个无公理。
固定源整文件/片段哈希、正式锚及稳定路径经过 source verifier 验证。

独立 Math Workspace prepare、lean verify/capture/build/coverage/dependencies 均完成；
实际正式页 bookKey=book-point-set-topology、chapter=18601、issueCount=0；
独立 prepare 零错误警告。与前面17802页临时联合扫描有1个跨章编号间距 chapter-gap
警告，零错误；不擅动既往其他章页。本例不新增具名同义定理，因此0本地Lean命名锚，
coverage如实列该命题无本地具名锚；按已验证Mathlib源索引计直接复用，
不冒充本地BuildPassed项目证明。未修改旧批、共享入口、教材或配置。
