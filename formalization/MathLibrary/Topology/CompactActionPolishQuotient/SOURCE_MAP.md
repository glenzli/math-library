# 《点集拓扑》紧群连续作用的 Polish 轨道商

固定教材对象：第172章定理172.3（第53–64行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件、独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致，
整文件 SHA-256 `b8e62aca744c6a5f9bbcf4c633cb9de6be19ff61d8655021d61723c12a0a2ebf`。
实际不变度量公式、前置定理172.1、172.2和本定理第7–64行 SHA-256
`775930f8c5ed4e305a4e2000f1d4d706df231568a5e8f26a3cb6592f50097536`；
实际定理第53–64行 SHA-256 `6bd9c6b03125732475aa1feab6a1d55c9243bd1ff572563939d6b528748644fb`。

[Lean 模块](../CompactActionPolishQuotient.lean) 对应
[稳定锚 h-3fe6108ade75437b](../../../source-anchors/topology-compact-action-polish-quotient/01-compact-action-polish-quotient.md)。
只读依赖前批 [CompactActionInvariantMetric.lean](../CompactActionInvariantMetric.lean)
（SHA-256 `1aec2e8d825c4364595b54542fd08a68b83547d44875d777688ac34c5b437cf3`）
及 [CompactActionInvariantComplete.lean](../CompactActionInvariantComplete.lean)
（SHA-256 `f651e42334cf00bc8fe512733a59ab6564d3187a57a5d87e79a138eac254c723`），
都逐字复制隔离核验，分别是真正相容不变度量和其真实完备性。

## 数学内容

查 pinned Mathlib 和本库，已有实际轨道等价关系和商拓扑、紧集的实际 Hausdorff 度量、
两非空紧集的距离逼近和有限 Hausdorff 距离、非空紧集空间的完备性及第二可数性、
拓扑闭嵌入和均匀诱导映射的完备性等工具，直接复用；
未见本一般紧群连续作用 Polish 轨道商及真实最小距离定理。

对具有不变度量的等距作用，实际紧轨道 `orbitCompact` 是紧 G 经连续作用的像，
含单位元所得 x，所以构造真实 NonemptyCompacts X。两真实轨道集相同当且仅当
MulAction.orbitRel，因此 `quotientOrbit` 下降到该等价关系的实际商拓扑空间，
作为连续单射进入实际 Hausdorff 非空紧集空间。
因为每个实际群元素同时作用于 x 与 y 不改距离，配对证明
d_H(Gx,Gy) ≤ d(x,y)，从而轨道映射 1-Lipschitz 并下降为连续商映射。

第一条锚定 `orbitCompact_dist_min`：任给 g，Gy 与 G(gy) 是同一实际紧集，
前述不等式给 d_H(Gx,Gy) ≤ d(x,gy)。紧群上的连续实函数 g↦d(x,gy) 达到最小。
若实际 Hausdorff 距离小于该最小值，由 x 在自身轨道中、实际 Hausdorff 距离逼近引理
选到 Gy 中严格更近的一点，矛盾。所以是真正达到的最小值，不只近似或上界。

第二条 `quotientOrbit_closedEmbedding`：为证明实际闭嵌入，
对商空间任意闭集 A，取 A 的轨道像闭包中任意实际非空紧集 K。
取 x∈K。任意 ε>0，从 A 像选真实轨道 Gy 与 K 的距离 <ε，
并由 Hausdorff 距离逼近选 z∈Gy 距 x <ε；z 的商像仍在 A。
因 q 连续且 A 闭，x 在其闭原像中。另一方面由轨道映射 1-Lipschitz 及三角不等式，
d_H(K,Gx) ≤ d_H(K,Gz)+d(z,x)<2ε，任意性给两个实际紧集相等。
因此 K 在 A 的轨道像中，实际证明商到 hyperspace 为闭映射，
再结合先前的连续性和单射性得到真正 IsClosedEmbedding。

定义 `quotientMetric`，沿该实际拓扑闭嵌入拉回真实 Hausdorff 度量，
显式选择 MetricSpace，不注册全局实例。
第三条 `quotientMetric_topology` 给实际新度量底拓扑恰是原商拓扑；
第四条 `quotientMetric_dist_eq` 给实际新度量距离恰为两真实轨道的 Hausdorff 距离；
第五条 `quotientMetric_dist_min` 给商代表距离的真正达到最小公式。
第六条 `quotientMetric_complete` 在原度量完整时，由 Mathlib 真 NonemptyCompacts 完整，
实际闭嵌入的范围完整，再由实际拉回度量中的相应等距映射及均匀诱导性质，
证真正 CompleteSpace，而非仅形式上存在某完备度量。

第七条 `compact_action_quotient_polish` 完成原较一般的 Polish 结论：
对原 X 选真实相容完备度量，由前批172.1与172.2得到实际相容不变完备度量，
真实距离不变性质转换为 IsIsometricSMul，应用前面构造的真实商 MetricSpace 和完备性。
原 X 第二可数，因此实际 NonemptyCompacts 第二可数，沿已证闭嵌入迁移到商空间。
从而原商拓扑中得到 PolishSpace。G 的群结构、紧拓扑及联合连续作用即足够，
不需额外 G Hausdorff 或群运算连续，也允许空 X，因此准确涵盖原文假设。

三真实外部例：原文非空紧 Hausdorff 拓扑群的 Polish 商、实际相容完整商度量
及逐对真实达到的最小值、真实商拓扑的闭嵌入。
本批只计定理172.3一个编号数学对象，七条锚定公开定理、七条公开支持声明（含三个定义）、
两条私有支持证明；未另计其后的收敛讨论或习题。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.CompactActionPolishQuotient` 通过（1891 jobs），
外部三实际例通过；全部十六新声明（含两个私有证明和全部支持定义）
传递依赖仅 `propext`、`Classical.choice`、`Quot.sound`，无新增公理或占位证明。
共享 `verify_sources.py` 核验固定原文整文件、片段双哈希、真实锚、
七公开声明和公理；额外逐字对比独立审核稿。
Math Workspace 独立投影 prepare、lean verify/capture/build/coverage/dependencies 通过；
3锚14公开锚定声明（含两个既有模块），零未知、零漂移、实际内核构建通过。
此批精确路径已在全局同号页问题发现前声明，故保留稳定独立锚路径和精确索引；
隔离投影扫描通过，不宣称修复所有全局跨书章节号冲突。
不改原教材、旧批锚、共享入口/配置或其他路径。
