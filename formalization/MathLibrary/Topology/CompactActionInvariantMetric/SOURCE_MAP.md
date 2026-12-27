# 《点集拓扑》紧群作用的相容不变度量

固定教材对象：第172章定理172.1（第14–37行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件、独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致，
整文件 SHA-256 `b8e62aca744c6a5f9bbcf4c633cb9de6be19ff61d8655021d61723c12a0a2ebf`。
含原距离公式、其达到性与完整证明第7–37行 SHA-256
`1ca7aa24e4949c6c68cd1e46e460fd8342c36adcaa691a0f43bbd3c2b1865f9d`，
定理第14–37行 SHA-256 `04fdefae39292d5dd084684b203c94d399deac30dced6b6a2b1ca23f4b9e9472`。

[Lean 模块](../CompactActionInvariantMetric.lean) 对应
[稳定锚 h-8b79019dea05126a](../../../source-anchors/topology-compact-action-invariant-metric/01-compact-action-invariant-metric.md)。
本模块只依赖固定 Mathlib，无本库旧模块依赖。

## 数学内容

查 pinned Mathlib 和本库，未见此精确紧群作用最大轨道距离构造的相容不变度量定理。
已有真正紧域连续映射空间一致度量、其点态距离上确界与紧开拓扑、
联合连续映射转置的连续性、固定点求值的连续性、连续左逆的拓扑嵌入、
沿拓扑嵌入拉回相容度量等结果直接复用。

构造实际 `orbitFunction`：将 x 映射到真实 C(G,X) 中的函数 g↦gx。
由联合连续作用可知转置 F 连续；单位元处的连续求值 E 满足 E(F(x))=x，
故真实映射 F 为拓扑嵌入（`orbitFunction_embedding`）。
定义真实 `invariantMetric` 为沿该拓扑嵌入拉回 C(G,X) 的实际一致度量。
这使距离具备全部度量公理，并与原拓扑相容。它是显式选择的 MetricSpace，
不注册全局实例，以免替换原距离。

五条公开锚定定理：

1. `invariantMetric_topology` 给实际拉回度量底拓扑和原度量底拓扑相等；
2. `invariantMetric_dist_eq_iSup` 证明该真实度量的距离恰为各群元素作用后原距离的上确界；
3. `invariantMetric_dist_max` 利用紧 G 上真实连续实值距离函数的最大值，
   给实际达到距离的群元素，同时证所有群元素的对应距离不超过该值。
   所以真实拉回度量就是教材定义的最大值，而不是只给存在某相容度量；
4. `dist_le_invariantMetric` 使用单位元处的坐标，证明原度量受新度量控制；
5. `invariantMetric_smul` 固定任意群元素 a，对作用前后的两个真实最大点分别做
   右乘 a 及其逆元的重索引，给双向不等式，证明对新度量每个作用都是等距映射。

该证明通过紧开函数空间与真实拓扑嵌入复用 Mathlib 已有结果，
不再重复证明教材中的管状引理。这完整实现原定理实际度量及其公式、相容性和等距性。
所需条件不过是 G 的紧拓扑、群结构及联合连续作用；不需要额外要求 G 的拓扑
Hausdorff、群运算连续或 X 非空，准确包含原文假设。
外部实际3例检查明确区分原度量和新度量的原定理存在形式、原度量下界、
及原作用若已经等距则新旧距离相等。本次只计定理172.1一个编号数学对象，
五条公开锚定声明，另有两个支持定义和一个支持定理；
未声称172.2、172.3或练习另行完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.CompactActionInvariantMetric` 通过（1880 jobs），
外部3例实际编译；全部八条新声明（含支持定义和定理）传递依赖仅
`propext`、`Classical.choice`、`Quot.sound`，无新增公理和占位证明。
共享 `verify_sources.py` 校验固定原文整文件哈希、片段与实际锚、
实际 Lean 声明及公理；额外逐字对比独立审核稿。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 均通过；
1锚5公开锚定声明，零未知、零漂移、实际内核构建通过。
不修改原教材、共享入口或前批文件。
