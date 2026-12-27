# 《点集拓扑》紧超空间并运算的 Lipschitz 控制：Mathlib 直接复用

固定教材对象：第184章命题184.1（第12–20行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git、严格第二轮独审 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）与当前稿整文件逐字一致。
整文件 SHA-256 `81e3bde0802ca4d31f200329385d0ea75bf275b64c7260163c92f76d6ac03610`；
定义及命题7–20行 SHA-256 `79c80dedc774afd66b45eb53c1f23766848f557e4b578988869f9e43e5de1ddb`；
命题12–20行 SHA-256 `0e7d99d5b90e888c2496074d7b5abf56ddedb5ad5b9864c17d37aa0c6239e125`。

[匿名 Lean 语义复核模块](../HyperspaceUnionReuse.lean) 对应
[稳定锚 h-a266863a97b895d7](../../../source-anchors/book-point-set-topology/18401-hyperspace-union-reuse.md)。
实际独立书域页 book-point-set-topology/18401。

## 标准直接复用

Mathlib 实际 NonemptyCompacts 类型为非空紧子集；其 sup 的底层集合是实际并集，
由 TopologicalSpace.NonemptyCompacts.coe_sup；其实际实值度量是 Hausdorff 距离，
由 Metric.NonemptyCompacts.dist_eq。原文1-Lipschitz标准结论直接为
TopologicalSpace.NonemptyCompacts.lipschitz_sup。
利用 LipschitzWith.dist_le_mul、Prod.dist_eq、NNReal.coe_one 和实数单位乘法，
精确展开原文四集合的实 Hausdorff 距离最大值不等式；LipschitzWith.continuous
得到真实连续性。四个匿名 Lean 例分别检验真实1-Lipschitz、原文显式距离不等式、
连续性、底层集合的实际并集。均无需假设环境自身紧，仍要求每个超空间元素非空紧。

索引 status=mathlib，1个标准复用对象、零新增命名定义或定理。第184章其余两个
编号对象184.2、184.3此前已作为项目证明完成，本次不改它们的源码或旧锚。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 1659 jobs，四匿名例编译通过。
七个已有标准声明的公理真实打印且由 verify_sources.py 重放，
均仅依赖标准 propext、Classical.choice、Quot.sound。
固定源整文件/片段哈希、正式稳定锚及精确路径均经 source verifier 验证。

独立 Math Workspace prepare、lean verify/capture/build/coverage/dependencies 均完成；
正式书域 book-point-set-topology、chapter=18401、issueCount=0，独立 prepare 零错误警告。
与17802及18601页联合扫描仅有两处跨章编号间距 chapter-gap 警告、零错误。
已有184.2/184.3的原路径不参与迁移。
本例不新增具名同义定理，因此0本地新Lean具名锚；coverage如实列无本地具名锚，
按验证后的Mathlib源索引计直接复用，不冒充本地BuildPassed项目证明。
未修改旧批、共享入口、教材或配置。
