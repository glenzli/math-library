# 《点集拓扑》紧开求值映射的不连续反例

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 168 章命题 168.3（第 90–102 行）。
原文件 SHA-256 `f7a183fa690452025dd77da4dd1e01cef60e65f1bc066dd03181564e0dfccbe2`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-157-168-done`
的结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`，也与当前稿源逐字一致。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [CompactOpenEvalCounterexample.lean](../CompactOpenEvalCounterexample.lean)
对应 [稳定锚 h-35138081928c0b0a](../../../source-anchors/topology-compact-open-eval/01-compact-open-eval.md)。
公开定理 `not_continuousAt_eval_rat_zero` 断言在常值零映射与数值零的位置，
联合求值的 `ContinuousAt` 不成立。Mathlib 的 `ContinuousMap` 自带紧开拓扑，
有理数线与实线采用其通常拓扑，不额外给函数空间一致度量或假定联合求值连续。

证明先建立正规 Hausdorff 空间中没有紧邻域的点的更一般障碍。
若联合求值在常值零函数和该点连续，则值小于半的开邻域有乘积邻域原像；
由 `Filter.HasBasis.nhds_continuousMapConst` 利用现有库的常值映射紧开邻域基，
取得紧集以及含零的开集。点的邻域不能完全落在该紧集中，选出邻域内紧集外的点。
复用 Urysohn 引理分离紧集与外部单点，得到紧集上为零而该点为一的连续函数，
因此它满足函数邻域条件，但联合求值违反此前开邻域界。该构造对空紧集也有效。
最后复用 Mathlib `Rat.interior_compact_eq_empty`，证明有理数线的零点没有紧邻域，
直接应用这一障碍。没有重写紧开拓扑、Urysohn 引理或有理数线紧集无内点的库结论。
查询 pinned Mathlib 与本库未见该联合求值不连续反例的直接声明。
仅计命题 168.3；一个私有一般性辅助定理不计独立教材对象。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实 Lean 模块编译及隔离
`lake build MathLibrary.Topology.CompactOpenEvalCounterexample` 成功。
共享 `verify_sources.py` 在隔离项目核验一个原文对象双哈希及一个公开 Lean 定理的
类型、传递公理；另逐一打印公开定理与私有辅助定理的公理，两者仅依赖
`propext`、`Classical.choice`、`Quot.sound`。无 `sorry`、`admit` 或人为添加公理。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功：一个锚、一个公开声明匹配，零未知锚、
零漂移，一个构建通过。依赖查询成功，不以锚点匹配代替数学语义复核。
本次只形成独立 Lean 模块及来源对齐资料，不改变原文或共享导出入口。
