# 《点集拓扑》Čech 完备性的 Gδ 及闭子空间保持性

固定教材对象：第185章命题185.4（第55–59行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
严格独审 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）。
固定整文件 SHA-256 `fd6292bb9fb1aa5849adfb40969cca2e3da7bcaf68bf9060b622b1e09b55ebab`，
独审/当前整文件 SHA-256 `c9dc57cad46d7af264c40fedee10e1f50cb1df5c290024f75661be780be26bdf`。
整文件存在此前已记录的其他版本差异；本对象只使用、核对55–59行，
固定、独审、当前逐字一致 SHA-256
`a662b44dbcc6ec339265a3cf550bf260059a638c980f9c0d6d4b00d5d0bcb497`。
本论证直接从一个给定 Gδ 紧化见证出发，不触185.2，亦不引用或依赖
紧化无关性或其他未固定原文。

[真实 Lean 模块](../CechCompleteSubspaces.lean) 对应
[稳定锚 h-bc76b75db10641e9](../../../source-anchors/book-point-set-topology/18504-cech-complete-subspaces.md)。
实际独立书域 book-point-set-topology/18504。

## 数学语义与实现

给实际紧 Hausdorff 空间 K，真实稠密嵌入 e:X→K 且 range e 为 Gδ。
对任子集 Y，具体取 L=closure(e(Y))，并用 Mathlib 已有 IsDenseEmbedding.subtype
和 subtypeEmb 给真实继承拓扑 Y→L 的稠密嵌入。L 是实际紧 Hausdorff 闭包。
私有 range_subtypeEmb 精确证明其像等于连续嵌入 L→K 下 e(Y) 的逆像。
私有 gd_image 用实际Gδ表示与嵌入拓扑开集逆像得
e(Y)=range e∩⋂W_n，为环境中真实Gδ；并非假设相对Gδ自动是环境Gδ。

1. gdelta_subspace_compactification：对真实 Gδ 子空间，证明上述具体 L 紧、
   Hausdorff，限制嵌入稠密，实际像是 Gδ，四性质都出现于定理结论。
2. closed_subspace_compactification：对真实闭子空间 Y，利用
   IsEmbedding.closure_eq_preimage_closure_image 和其闭性，证明 L 内 e(Y)
   的逆像等于 range e 的逆像。于是由已知 range e 是 Gδ 得实际像 Gδ，
   不需要假设 Y 本身是 Gδ，亦得完整四性质。

这两个结果适用于教材的非空情形，实际上空情形仍成立。Mathlib 直接复用
标准Gδ交、连续逆像、闭紧子集、实际稠密子空间嵌入等基础事实；
没有发现任意给定Gδ紧化下的完整两类子空间紧化直接命名定理。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 897 jobs 成功，最终无编译警告。
两个外部导入例真实编译，将原紧化存在式转换为Gδ与闭子空间各自的紧化存在式，
没有隐藏依赖紧化无关性。两个公开锚定声明、两个私有支持证明实际均仅依赖
propext、Classical.choice、Quot.sound。source verifier 实际验证1 proved记录、
2公开声明公理回放、完整固定原文/片段哈希和稳定锚。

Math Workspace prepare、lean verify/capture/build/coverage/dependencies：
1 matched/current/BuildPassed、2锚定声明、0 unknown。实际书域18504 issueCount=0，
独立prepare零错误警告；与前后18401、18601联合扫描两处跨章编号间距
chapter-gap 警告、零错误。未调整此前旧批、共享入口、教材或受限185.2范围。
