# 《点集拓扑》真度量空间的 Fell 超空间紧可度量

固定教材对象：第 182 章定理 182.2（第 47–51 行），
固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`。
[精确来源索引](SOURCE_INDEX.jsonl)。
整文件 SHA-256 `75445a085b9051d5673312b55646d2db8e481b74e2f1596162b02bcea71e0721`；
原文定理片段 SHA-256 `ab382acebda36b7dd8bd10c7f97d55b324de2d6d8e46015a68d96fdd5cf2eaf6`；
含前置定义和同胚定理的第 7–51 行 SHA-256 `0985e944f3a948f1de8f672186e80e6a0b141a27372415c402f2bf75844dbdad`。
独立第二轮严格数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）与当前稿源的整文件和上述片段均逐字一致。

[Lean 模块](../FellCompactMetrizable.lean) 对应
[稳定锚 h-e74d7031ded80ca7](../../../source-anchors/topology-fell-compact-metrizable/01-fell-compact-metrizable.md)。
直接复用前批真实同胚 `math1228-topo-fell-one-point-validated` 的
[FellOnePoint.lean](../FellOnePoint.lean)，模块 SHA-256
`26853cf87fe1c1c2e2f546e8274a09c384e28ca76646415006d52a8c22429219`，独立隔离目录逐字复制，不修改前批。

## 数学内容

查验 pinned Mathlib 及本库，已有真度量空间局部紧、第二可数，
实际 `OnePoint` 紧且局部紧 Hausdorff 情形的正规性、Hausdorff 性；
Urysohn 定理、非空紧集 Vietoris 空间紧性、其 Hausdorff 度量与 Vietoris 拓扑兼容，
故直接采用这些基础结构/定理；无现成 Fell 结论或实际一点紧化的此第二可数结果。
私有 `secondCountable_onePoint` 构造实际一点紧化的可数开基。
包括原空间可数基的开像和所有整数半径闭球像的补集，并证明各元素开、基族可数。
对原空间点，取相对开集中的原空间基元素；对额外点，任意开邻域之补的原空间逆像
为紧集，故有界；选择一个整数半径将之覆盖，得到对应的含额外点的基元素包含于开邻域。
逐点验证基判据，因此得到实际一点紧化第二可数性。
私有 `infinityCompacts_closed` 证明实际非空紧集 Vietoris 空间中含无穷远点的
子集为闭：等价于命中闭单点。没有假定超空间中的闭集可以任意代替紧集。

公开定理 `fell_compact_t2_metrizable` 在真实 `OnePoint X` 上用前述可数基和
Urysohn 可度量化取得相容度量，复用 Mathlib 的 Hausdorff 度量赋予实际 Vietoris
非空紧集超空间相容度量（Mathlib 的 Hausdorff uniformity 明确保留原 Vietoris topology）。
含额外点的闭子空间因而紧、Hausdorff、可度量。用前批定理182.1真实同胚
将全部三种性质传回独立生成命中开集与避开紧集的 `Fell X`。
外部导入例验证实数空间的三种性质，并对任意非空真度量空间验证存在一个实际 MetricSpace
使其诱导拓扑字段与原 `instFellTopology X` 定义相等。
只有此新编号对象1个、公开锚定声明1条、私有支撑定理2条，不重复计入前批同胚。
不声称已形式化182.3中具体截断距离的级数度量。

## 验收

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.FellCompactMetrizable` 通过（1735 jobs）。
真实外部导入例通过；分别打印全部三条新声明的公理，均仅依赖
`propext`、`Classical.choice`、`Quot.sound`，无新增公理及占位证明。
共享 `verify_sources.py` 校验固定一个原文对象的整文件/片段双哈希、
实际锚和一条公开声明及其传递公理。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 通过，
本次与前批只读依赖共两锚两公开声明，零未知、零漂移、构建通过；本次仅增加一锚一声明。
隔离目录复制依赖锚时只改文件名，内容逐字一致。
未修改教材、前批成果或共享导出入口。
