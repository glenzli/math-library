# 《点集拓扑》Kuratowski 收敛与截断距离的局部一致收敛

固定教材对象：第 181 章定理 181.3（第 64–76 行），
固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`。[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件 SHA-256 `0b3845b53215395a4c6a314e5661728d6a86e2ec036fd1c5697127099d05f97f`，
独立第二轮严格数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）及当前稿源整文件 SHA-256 `736bc1e7931dc6832797d7d0d484de7973164ed5d08a37b94c24cec0af3f0a54`。
差别仅在第41行无关示例措辞（说明实数列单点如何离开固定有界邻域）。
原文定义第7–17行逐字一致，SHA-256 `3aed846062932706b0c4392f0f4c8ef4b020a1fcc92adce015d2759979f5f23d`；
命题181.2及截断距离定义与本定理全部第45–76行精确一致，
SHA-256 `572b0c68855cf347f48785c93a9725d80a6186efbf69eb9e4fa44c05aa7eda48`；
本定理精确片段 SHA-256 `4ebac949062a2c8afd300217016e6cfe7d24061fd255021043793e1d23e69a25`。
清楚区分整文件版本差异和独立审核实际数学对象一致性。

[Lean 模块](../KuratowskiTruncatedDistance.lean) 对应
[稳定锚 h-8d157c0834852381](../../../source-anchors/topology-kuratowski-truncated-distance/01-kuratowski-truncated-distance.md)。
直接复用前批已发布的 [KuratowskiLimits.lean](../KuratowskiLimits.lean)，
定理181.2真正的命中开集/避开紧集等价，逐字依赖模块 SHA-256
`27090358a2a1287ea56025935ba1acb8927a3464eb3dfd209e7858514d2e3e64`；本次不修改其定义及结果。

## 数学内容

查验 pinned Mathlib 和本库，直接采用实际非空集合的 `Metric.infDist` 性质、
Lipschitz 裁剪、紧性有限开覆盖、逐点及一致收敛的过滤器表示，不重新实现这些现成基础；
未发现本次三条件的现成 Kuratowski 收敛定理。
本次 `truncatedDistance` 为真实实值函数：集合非空时 `min 1 (infDist x A)`，
空集时恒1（注意 Mathlib 的未截断实值 `infDist x ∅` 为0，不能直接照搬）。
支撑声明证明截断距离取值于 [0,1]、1-Lipschitz、闭集恰为零点集。
另证其小于半径 `r ≤ 1` 当且仅当有实际集合点距离小于该半径；集合中任一点给出距离上界。

`distance_pointwise_of_kuratowski`：复用题181.2正向命中及紧集避开结果。
给定正 ε，若目标截断距离加 ε 已超过1，上界直接成立；否则选择距离接近的目标集点，
其 ε/2 开球最终受命中并作距离三角估计得上界。
下界若目标值减 ε 已小于0，直接成立；否则取目标截断距离减 ε/2 为半径，
闭球与目标不交，真度量性确保闭球紧，故最终避开并给出所需下界。
真实 ε 准则和绝对值不等式证明逐点趋向目标函数。

`kuratowski_of_distance_pointwise`：目标集内截断距离为0，任一足够小的正半径开球最终命中，
故目标集包含于下极限；目标集外截断距离严格正，逐点极限使半径取该数值一半的开球最终避开，
不属于上极限。上下极限夹逼为真正目标闭集；不需要额外假设序列各项非空。
`compact_uniform_of_pointwise`：对任意紧集以 ε/3 小球取有限覆盖，
逐点收敛在有限个球心取得共同最终阈值，用两次1-Lipschitz及三项距离三角不等式，
证明在整个紧集上的一致收敛。反向取单点紧集得到逐点收敛。
公开锚定 `kuratowski_iff_truncated_distance` 以两个完整双向等价落实三条件全部等价。
原文序列为闭集，这里进一步不要求各项闭，只要求目标闭，仍包含教材情形；
空的输入和目标都允许。真实外部导入例验证空集和单点截断距离公式、实数空目标的等价、
及原教材闭集序列首尾两条件完整等价。
只计定理181.3一个编号对象、一条公开锚定定理，另外1公开定义3公开支撑定理5私有支撑定理。
不重复前批定理181.2或声称定理182.3已完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.KuratowskiTruncatedDistance` 通过（1649 jobs），
外部导入例通过；10项实际新声明（含公开、私有和定义）公理均仅
`propext`、`Classical.choice`、`Quot.sound`，无占位证明及新增公理。
共享 `verify_sources.py` 校验一个固定原文对象整文件/片段双哈希及一条公开锚定证明公理，
并额外列明实际审核源与当前源相关片段的逐字比对。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 通过：
本次与前批只读依赖合计2锚2公开锚定声明，零未知零漂移、实际构建成功。
隔离目录复制依赖锚时仅改文件名，内容不变。
未修改教材、旧模块或共享导出入口。
