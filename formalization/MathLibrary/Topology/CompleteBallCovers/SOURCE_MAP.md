# 《点集拓扑》完备度量空间的逐层开球覆盖

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 187 章命题 187.4（第 80–84 行；完备覆盖序列及有限交性质定义见第 7–16 行）。
原文文件 SHA-256
`5966625b604ee1f2a3f50d29d4952150c17ede8d7b1d05304b98b56e56152285`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
的结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`，与当前稿源逐字一致。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [CompleteBallCovers.lean](../CompleteBallCovers.lean)
对应 [稳定锚 h-9d440a56c63acff5](../../../source-anchors/topology-complete-ball-covers/01-complete-ball-covers.md)。
新支持定义 `CompleteOpenCoverSequence` 严格表达教材定义 187.1：
每层是一个开覆盖；对任意闭集族 A，要求所有有限子族的交非空（包含空子族），
并且对每层存在 A 中某个闭集整体包含于该层某个覆盖成员，结论 A 的整个交非空。
不将完整包含削弱为相交，也不假设所选闭集嵌套。查验 pinned Mathlib 与本库
未发现这一教材完备开覆盖序列定义或具体小球覆盖的现成结论；
直接复用已有 `generate_neBot_iff`、`Metric.cauchy_iff`、
`CompleteSpace.complete` 与闭集极限事实，不重复定义基础设施。

公开定理 `dyadic_ball_covers_complete` 对完备度量空间的实际开球族给出
该性质。在从零开始的自然数 m 层使用半径 (1/2)^(m+2)，恰为教材从 n=1 开始的
2^(-n-1)，即 m=n-1。
私有支持定理实际证明任意正半径序列趋零的版本：开球全体构成开覆盖；
给定满足定义的闭集族，由有限交性质得到其生成滤子非平凡，每个闭族成员皆属于滤子。
任给正 ε，选半径小于 ε/2 的层，由完整包含条件取得滤子中包含于该小球的闭集，
用三角不等式证明任意两点距离小于 ε。因此真实满足度量 Cauchy 滤子判据，
再由完备性取得极限。闭族的任一成员都是滤子中的闭集，故包含该极限，得到全交非空。
最后用已有幂收敛定理证明特定半径序列趋零。
外部导入例实际在原文非空条件下展开定义，取得所给任意闭集族的真实公共点，
无需额外要求选出的闭集彼此嵌套。空空间也满足该形式命题，因定义的有限交性质已排除
空空间上的闭族。仅计原文命题 187.4 一个数学对象、一个公开声明，
另一个私有支持定理及一个新支持定义不额外计数；未声称 Čech 完备性等价已形式化。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离项目真实 `lake build MathLibrary.Topology.CompleteBallCovers`
通过（1643 jobs）。逐一打印公开定理及私有支持定理的公理，
均只依赖 `propext`、`Classical.choice`、`Quot.sound`；
新支持定义不依赖任何公理。无 `sorry`、`admit` 或人为增加公理。
共享 `verify_sources.py` 验证一个实际原文对象双哈希及公开 Lean 声明具体类型与传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过，一个锚匹配一个公开声明，零未知锚、零漂移、
真实构建通过。未修改原文、其他成果或共享导出入口。
